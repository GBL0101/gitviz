#!/usr/bin/env python3
"""
gitviz.py - Git のオブジェクト（commit / tree / blob / tag）と参照の関係を、
リアルタイムに DAG（有向非巡回グラフ）として描く学習用ツール

  使い方:   python3 gitviz.py [リポジトリのパス] [オプション]
  例:       python3 gitviz.py ~/practice
            → ブラウザで http://localhost:8765 が開く。別のターミナルで git を操作すると、
              .git の変化を検知して図が更新される

  オプション:
    --port 8765         待ち受けるポート（使用中なら次の番号を試す）
    --interval 0.3      .git を確認する間隔（秒）
    --max-commits 2000  サーバーが送るコミットの上限（新しい順）。画面に描く数は画面で調整できる
    --history 2000      保持する変化の数（reflog から再構成した過去の分も含む）
    --no-past           起動時に reflog から過去を再構成しない
    --host 127.0.0.1    待ち受けるアドレス。WSL で Windows から開けないときだけ 0.0.0.0 に
    --no-open           ブラウザを自動で開かない

  必要なもの: Python 3.8 以上と git だけ（外部ライブラリは不要）

  仕組み（実体）:
    1. interval ごとに .git の中の HEAD・index・refs/・logs/・objects/xx/ などの
       「更新時刻とサイズ」だけを確認する（stat。1回あたり1ミリ秒未満）
    2. 変化があり、ロックファイル（index.lock など）が消えて落ち着いたら、git コマンドで読み直す
       - git cat-file --batch-all-objects でオブジェクトの一覧
       - 新しく増えた commit / tree / tag だけを git cat-file --batch で読む（中身は不変なので覚えておく）
       - git for-each-ref・.git/HEAD・git ls-files -s・logs/ に追記された行（reflog）
    3. 前の状態との差分（増えたオブジェクト・書き換わった参照・インデックスの変化）を計算し、
       Server-Sent Events でブラウザに送る
    .git には一切書き込まない（git status も --no-optional-locks で実行する）
"""
import argparse
import json
import os
import queue
import shutil
import subprocess
import sys
import threading
import time
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

# ---------------------------------------------------------------- 設定
SPECIAL_HEADS = ['ORIG_HEAD', 'MERGE_HEAD', 'CHERRY_PICK_HEAD', 'REVERT_HEAD', 'FETCH_HEAD']
WATCH_FILES = ['HEAD', 'index', 'packed-refs', 'logs/HEAD'] + SPECIAL_HEADS
LOCK_FILES = ['index.lock', 'HEAD.lock', 'packed-refs.lock']
HISTORY_MAX = 2000          # 保持する変化の数（--history で変更）
ZERO = '0' * 40
LOCK_TIMEOUT = 5.0          # ロックファイルが消えないとき、この秒数で諦めて読み直す（異常終了で残った場合）
DETAIL_LIMIT = 20000        # オブジェクトの中身を表示する最大バイト数
HEX = set('0123456789abcdef')


def is_hash(s):
    return len(s) in (40, 64) and set(s) <= HEX


# ---------------------------------------------------------------- リポジトリの読み取り
class Repo:
    """1つのリポジトリを読み取る。.git には書き込まない"""

    def __init__(self, path, max_commits):
        self.path = os.path.abspath(path)
        self.max_commits = max_commits
        if not shutil.which('git'):
            sys.exit('エラー: git コマンドが見つかりません')
        try:
            self.gitdir = self.text('rev-parse', '--absolute-git-dir').strip()
        except subprocess.CalledProcessError:
            sys.exit(f'エラー: {self.path} は Git リポジトリではありません')
        self.bare = self.text('rev-parse', '--is-bare-repository').strip() == 'true'
        self.cache = {}          # ハッシュ -> 解析した中身（オブジェクトは不変なので消さない）
        self.log_pos = {}        # logs/ のファイル -> 読み終えたバイト位置
        self.logs_ready = False  # 起動時の既存の reflog は読まない
        self.pack_index = {}     # (idxファイル名, 更新時刻) -> そのpackに入っているハッシュの集合

    # ---- git の呼び出し
    def run(self, *args, inp=None):
        r = subprocess.run(['git', '--no-optional-locks', *args], cwd=self.path, input=inp,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
        return r.stdout

    def text(self, *args):
        return self.run(*args).decode('utf-8', 'replace')

    def g(self, *parts):
        return os.path.join(self.gitdir, *parts)

    # ---- 変化の検知（stat だけ）
    def signature(self):
        sig = []
        for f in WATCH_FILES:
            try:
                st = os.stat(self.g(f))
                sig.append((f, st.st_mtime_ns, st.st_size))
            except OSError:
                sig.append((f, None))
        for top in ('refs', 'logs/refs'):
            for root, _dirs, files in os.walk(self.g(top)):
                for fn in files:
                    p = os.path.join(root, fn)
                    try:
                        st = os.stat(p)
                        sig.append((p, st.st_mtime_ns, st.st_size))
                    except OSError:
                        pass
        try:
            with os.scandir(self.g('objects')) as it:
                for e in it:
                    if e.is_dir() and (len(e.name) == 2 or e.name == 'pack'):
                        sig.append((e.name, e.stat().st_mtime_ns))
        except OSError:
            pass
        for d in ('rebase-merge', 'rebase-apply'):
            sig.append((d, os.path.isdir(self.g(d))))
        return tuple(sig)

    def locked(self):
        return any(os.path.exists(self.g(f)) for f in LOCK_FILES)

    # ---- オブジェクトの解析
    @staticmethod
    def parse(t, data):
        if t == 'tree':
            entries, i = [], 0
            while i < len(data):
                sp = data.index(b' ', i)
                nul = data.index(b'\0', sp)
                mode = data[i:sp].decode()
                name = data[sp + 1:nul].decode('utf-8', 'replace')
                child = data[nul + 1:nul + 21].hex() if len(data) >= nul + 21 else ''
                i = nul + 21
                kind = 'tree' if mode == '40000' else ('commit' if mode == '160000' else 'blob')
                entries.append([name, kind, child, mode])
            entries.sort(key=lambda e: (e[1] != 'tree', e[0]))
            return {'t': 'tree', 'e': entries}
        head, _, msg = data.decode('utf-8', 'replace').partition('\n\n')
        subject = (msg.strip().splitlines() or [''])[0]
        if t == 'commit':
            o = {'t': 'commit', 'tree': None, 'p': [], 'ts': 0, 'a': '', 's': subject}
            for line in head.splitlines():
                if line.startswith('tree '):
                    o['tree'] = line[5:]
                elif line.startswith('parent '):
                    o['p'].append(line[7:])
                elif line.startswith('committer '):
                    try:
                        o['ts'] = int(line.split()[-2])
                    except (ValueError, IndexError):
                        pass
                elif line.startswith('author '):
                    o['a'] = line[7:].rsplit(' ', 2)[0]
            return o
        if t == 'tag':
            o = {'t': 'tag', 'o': None, 'ot': '', 'n': '', 's': subject, 'ts': 0}
            for line in head.splitlines():
                if line.startswith('tagger '):
                    try:
                        o['ts'] = int(line.split()[-2])
                    except (ValueError, IndexError):
                        pass
                elif line.startswith('object '):
                    o['o'] = line[7:]
                elif line.startswith('type '):
                    o['ot'] = line[5:]
                elif line.startswith('tag '):
                    o['n'] = line[4:]
            return o
        return {'t': t}

    def read_objects(self, hashes):
        """git cat-file --batch で中身を読み、cache に入れる"""
        if not hashes:
            return
        out = self.run('cat-file', '--batch', inp=('\n'.join(hashes) + '\n').encode())
        i = 0
        while i < len(out):
            nl = out.index(b'\n', i)
            parts = out[i:nl].decode().split()
            i = nl + 1
            if len(parts) < 3:           # missing
                continue
            h, t, size = parts[0], parts[1], int(parts[2])
            self.cache[h] = self.parse(t, out[i:i + size])
            i += size + 1

    # ---- reflog（何が起きたかの見出しに使う）
    def read_new_logs(self):
        """logs/ に追記された行だけを読む（バイト位置を覚えておく）"""
        msgs = []
        base = self.g('logs')
        for root, _dirs, files in os.walk(base):
            for fn in files:
                p = os.path.join(root, fn)
                ref = os.path.relpath(p, base)
                try:
                    size = os.path.getsize(p)
                    pos = self.log_pos.get(p, 0)
                    if size < pos:           # 書き直された（reflog expire など）
                        pos = size if self.logs_ready else 0
                    if not self.logs_ready:
                        self.log_pos[p] = size
                        continue
                    with open(p, 'rb') as f:
                        f.seek(pos)
                        chunk = f.read()
                    self.log_pos[p] = pos + len(chunk)
                except OSError:
                    continue
                for line in chunk.decode('utf-8', 'replace').splitlines():
                    meta, _, msg = line.partition('\t')
                    f2 = meta.split()
                    msgs.append({'ref': ref, 'old': f2[0] if f2 else '', 'new': f2[1] if len(f2) > 1 else '', 'msg': msg})
        # 削除された logs ファイルは忘れる
        for p in [p for p in self.log_pos if not os.path.exists(p)]:
            del self.log_pos[p]
        self.logs_ready = True
        return msgs

    # ---- 状態の読み直し
    def read_refs(self):
        refs = {}
        for line in self.text('for-each-ref', '--format=%(refname)%00%(objectname)%00%(symref)').splitlines():
            name, h, sym = (line.split('\0') + ['', ''])[:3]
            refs[name] = ('ref: ' + sym) if sym else h
        for f in ['HEAD'] + SPECIAL_HEADS:
            try:
                with open(self.g(f), encoding='utf-8', errors='replace') as fh:
                    v = fh.read().strip()
            except OSError:
                continue
            refs[f] = v if v.startswith('ref: ') else (v.split()[0] if v else '')
        return refs

    def ref_locations(self, refs):
        """参照の実体が、個別のファイル（loose）か、packed-refs の1行（packed）か"""
        return {n: ('loose' if os.path.isfile(self.g(n)) else 'packed') for n in refs}

    def read_index(self):
        index, status = {}, []
        if self.bare:
            return index, status
        for rec in self.run('ls-files', '-s', '-z').split(b'\0'):
            if not rec:
                continue
            meta, _, path = rec.partition(b'\t')
            mode, h, stage = meta.decode().split()
            key = path.decode('utf-8', 'replace') + ('' if stage == '0' else f'  [stage {stage}]')
            index[key] = h
        status = self.text('status', '--porcelain=v1', '--untracked-files=normal').splitlines()
        return index, status

    def reachable(self, *args):
        try:
            out = self.text('rev-list', '--objects', *args)
        except subprocess.CalledProcessError:
            return set()
        return {ln.split(' ', 1)[0] for ln in out.splitlines() if ln.strip()}

    def storage(self):
        loose, packs = 0, []
        try:
            for e in os.scandir(self.g('objects')):
                if e.is_dir() and len(e.name) == 2:
                    loose += len(os.listdir(e.path))
            packs = sorted(x for x in os.listdir(self.g('objects', 'pack')) if x.endswith('.pack'))
        except OSError:
            pass
        return loose, packs

    def limit(self, types, index):
        """描く範囲（大きなリポジトリでは新しいコミットから max_commits 個と、そこから辿れるもの）"""
        commits = [h for h, t in types.items() if t == 'commit']
        if len(commits) <= self.max_commits:
            return set(types), False
        keep = sorted(commits, key=lambda h: self.cache[h].get('ts', 0), reverse=True)[:self.max_commits]
        shown = set(keep)
        stack = [self.cache[c]['tree'] for c in keep if self.cache[c].get('tree')]
        while stack:
            t = stack.pop()
            if t in shown or t not in types:
                continue
            shown.add(t)
            for _n, kind, child, _m in self.cache[t].get('e', []):
                if kind == 'tree':
                    stack.append(child)
                elif child in types:
                    shown.add(child)
        shown |= {h for h, t in types.items() if t == 'tag' and self.cache[h].get('o') in shown}
        shown |= {v for v in index.values() if v in types}
        return shown, True

    def snapshot(self):
        listing = self.text('cat-file', '--batch-all-objects', '--unordered',
                            '--batch-check=%(objectname) %(objecttype) %(objectsize)')
        types, sizes = {}, {}
        for line in listing.splitlines():
            p = line.split()
            if len(p) == 3:
                types[p[0]], sizes[p[0]] = p[1], int(p[2])
        self.read_objects([h for h, t in types.items() if h not in self.cache and t in ('commit', 'tree', 'tag')])
        for h, t in types.items():
            self.cache.setdefault(h, {'t': t})['z'] = sizes[h]
        refs = self.read_refs()
        index, status = self.read_index()
        reach = self.reachable('--all')
        relog = self.reachable('--reflog') - reach
        loose, packs = self.storage()
        shown, truncated = self.limit(types, index)
        return {
            'types': types, 'shown': sorted(shown), 'reach': sorted(reach & shown), 'reflog': sorted(relog & shown),
            'refs': refs, 'refloc': self.ref_locations(refs), 'index': index, 'status': status, 'logs': self.read_new_logs(),
            'loose': loose, 'packs': packs, 'total': len(types),
            'commits': sum(1 for t in types.values() if t == 'commit'), 'truncated': truncated,
            'rebase': os.path.isdir(self.g('rebase-merge')) or os.path.isdir(self.g('rebase-apply')),
        }

    # ---- 過去の再構成（reflog を最初から再生する）
    def read_log_files(self):
        """logs/ を読み、HEAD の行と、ほかの参照ごとの行を、書かれた順のまま返す"""
        head, others, base = [], {}, self.g('logs')
        for root, _dirs, files in os.walk(base):
            for fn in sorted(files):
                p = os.path.join(root, fn)
                ref = os.path.relpath(p, base)
                try:
                    with open(p, encoding='utf-8', errors='replace') as f:
                        lines = f.read().splitlines()
                except OSError:
                    continue
                rows = []
                for line in lines:
                    meta, _, msg = line.partition('\t')
                    f2 = meta.split()
                    if len(f2) < 4:
                        continue
                    try:
                        ts = int(f2[-2])
                    except ValueError:
                        continue
                    rows.append({'ts': ts, 'ref': ref, 'old': f2[0], 'new': f2[1], 'msg': msg})
                if ref == 'HEAD':
                    head = rows
                else:
                    others[ref] = rows
        return head, others

    def log_events(self, extra=()):
        """HEAD の reflog の順番を軸に、ほかの参照の行を対応づけて、出来事の列を作る"""
        head, others = self.read_log_files()
        events = [[r] for r in head]
        loose = list(extra)
        for ref, rows in others.items():
            short = ref.split('/', 2)[-1] if ref.startswith('refs/heads/') else None
            j0 = 0
            for r in rows:
                hit = None
                for j in range(j0, len(head)):
                    hr = head[j]
                    if hr['ts'] > r['ts'] + 1:
                        break
                    if hr['ts'] < r['ts'] - 1:
                        continue
                    same = hr['new'] == r['new'] and (hr['msg'] == r['msg'] or r['msg'] in hr['msg'] or hr['msg'] in r['msg'])
                    created = short and r['msg'].startswith('branch: Created') and hr['msg'].startswith('checkout: moving from ') and hr['msg'].endswith(' to ' + short)
                    if same or created:
                        hit = j
                        break
                if hit is None:
                    loose.append(r)
                else:
                    events[hit].append(r)
                    j0 = hit
        # HEAD に対応しない行（push・fetch・git branch など）は時刻で差し込む
        loose.sort(key=lambda r: r['ts'])
        out, k = [], 0
        for ev in events:
            while k < len(loose) and loose[k]['ts'] < ev[0]['ts']:
                out.append([loose[k]])
                k += 1
            out.append(ev)
        out.extend([r] for r in loose[k:])
        # rebase の一連の出来事は1つにまとめる
        merged = []
        for ev in out:
            if merged and ev[0]['ref'] == 'HEAD' and ev[0]['msg'].startswith('rebase') and \
                    merged[-1][0]['ref'] == 'HEAD' and merged[-1][0]['msg'].startswith('rebase') and \
                    not merged[-1][0]['msg'].startswith('rebase (finish)') and \
                    not any(x['msg'].startswith('rebase (finish)') for x in merged[-1]):
                merged[-1].extend(ev)
            else:
                merged.append(ev)
        return merged

    def closure(self, roots, memo):
        """commit / tag / tree から辿れるオブジェクトの集合（commit の親は辿らない）"""
        res = set()
        for r in roots:
            if r in memo:
                res |= memo[r]
                continue
            got, stack = set(), [r]
            while stack:
                h = stack.pop()
                if h in got or h not in self.cache:
                    continue
                got.add(h)
                o = self.cache[h]
                if o['t'] == 'commit' and o.get('tree'):
                    stack.append(o['tree'])
                elif o['t'] == 'tag' and o.get('o'):
                    stack.append(o['o'])
                elif o['t'] == 'tree':
                    stack.extend(e[2] for e in o['e'])
            memo[r] = got
            res |= got
        return res

    def history_commits(self, starts):
        """参照の値から、親を辿って届く commit（と tag）"""
        seen, stack = set(), list(starts)
        while stack:
            h = stack.pop()
            if h in seen or h not in self.cache:
                continue
            seen.add(h)
            o = self.cache[h]
            if o['t'] == 'commit':
                stack.extend(o['p'])
            elif o['t'] == 'tag' and o.get('o'):
                stack.append(o['o'])
        return seen

    def reconstruct(self, snap, limit):
        """reflog を順に再生して、過去の状態の列を作る（インデックスとワークツリーは記録がないので空）"""
        types = dict(snap['types'])
        extra = [{'ts': self.cache[v].get('ts', 0), 'ref': k, 'old': ZERO, 'new': v, 'msg': '注釈付きタグを作成（tag オブジェクトの時刻から推定）'}
                 for k, v in snap['refs'].items() if k.startswith('refs/tags/') and types.get(v) == 'tag' and self.cache[v].get('ts')]
        events = self.log_events(extra)
        if not events:
            return []
        first_branch = next((r['ref'] for ev in events for r in ev if r['ref'].startswith('refs/heads/') and r['old'] == ZERO), None)
        if not first_branch:
            first_branch = next((('refs/heads/' + ev[0]['msg'].split(' to ')[-1]) for ev in events
                                 if ev[0]['ref'] == 'HEAD' and ev[0]['msg'].startswith('checkout: moving from ')
                                 and ' from ' in ev[0]['msg']), None)
            if first_branch:   # 最初の checkout の「from」側が最初のブランチ
                m = next(ev[0]['msg'] for ev in events if ev[0]['ref'] == 'HEAD' and ev[0]['msg'].startswith('checkout: moving from '))
                first_branch = 'refs/heads/' + m[len('checkout: moving from '):].split(' to ')[0]
        refs = {'HEAD': 'ref: ' + first_branch if first_branch else snap['refs'].get('HEAD', '')}
        tags = [h for h, t in types.items() if t == 'tag']
        loose_time = {}
        for h, t in types.items():
            if t in ('blob', 'tree'):
                try:
                    loose_time[h] = int(os.path.getmtime(self.g('objects', h[:2], h[2:])))
                except OSError:
                    pass
        memo, out, seen_new = {}, [], set()
        in_commits = self.closure([h for h, t in types.items() if t == 'commit'], memo)
        loose_time = {h: mt for h, mt in loose_time.items() if h not in in_commits}   # コミットに含まれないものだけ時刻で置く
        for ev in events:
            T = max(r['ts'] for r in ev)
            has_own = {r['ref'] for r in ev if r['ref'] != 'HEAD'}
            for r in ev:                                  # HEAD 以外の参照
                if r['ref'] == 'HEAD':
                    continue
                if r['new'] == ZERO:
                    refs.pop(r['ref'], None)
                else:
                    refs[r['ref']] = r['new']
                    seen_new.add(r['new'])
            for r in ev:                                  # HEAD（と、HEAD が指しているブランチ）
                if r['ref'] != 'HEAD':
                    continue
                seen_new.add(r['new'])
                msg = r['msg']
                if msg.startswith('checkout: moving from ') and ' to ' in msg:
                    target = msg.rsplit(' to ', 1)[1].strip()
                    looks_hash = len(target) >= 7 and set(target) <= HEX
                    refs['HEAD'] = r['new'] if looks_hash else 'ref: refs/heads/' + target
                    if not looks_hash and ('refs/heads/' + target) not in refs:
                        refs['refs/heads/' + target] = r['new']        # 記録が消えたブランチを推定
                elif msg.startswith('rebase') and 'returning to refs/heads/' in msg:
                    b = msg.split('returning to ', 1)[1].strip()
                    refs['HEAD'] = 'ref: ' + b
                    if b not in has_own:
                        refs[b] = r['new']                                # 記録が消えたブランチを推定
                elif msg.startswith('rebase (start)') or msg.startswith('rebase (pick)') or msg.startswith('rebase (continue)'):
                    pass                                                  # rebase の途中は HEAD が一時的に外れる
                elif refs['HEAD'].startswith('ref: '):
                    b = refs['HEAD'][5:]
                    if b not in has_own:                                  # ブランチの記録がなければ HEAD から推定
                        refs[b] = r['new']
                else:
                    refs['HEAD'] = r['new']
            reflog_commits = self.history_commits(seen_new)
            objs = self.closure(reflog_commits, memo)
            objs |= self.closure([t for t in tags if self.cache[t].get('ts', 0) <= T], memo)
            objs |= {h for h, mt in loose_time.items() if mt <= T}
            objs = {h for h in objs if h in types}
            starts = [v for k, v in refs.items() if not v.startswith('ref: ') and k not in ('ORIG_HEAD',)]
            reach = self.closure(self.history_commits(starts), memo) & objs
            relog = objs - reach - set(loose_time)
            sub = {h: types[h] for h in objs}
            shown, truncated = self.limit(sub, {})
            out.append({'types': sub, 'shown': sorted(shown), 'reach': sorted(reach & shown), 'reflog': sorted(relog & shown),
                        'refs': dict(refs), 'index': {}, 'status': [], 'logs': ev, 'loose': None, 'packs': None,
                        'total': len(objs), 'truncated': truncated, 'rebase': False,
                        'commits': sum(1 for h in objs if types[h] == 'commit'), 'past': True, 'when': T})
        return out[-limit:]

    # ---- 1つのオブジェクトの実体（ノードをクリックしたとき）
    def where(self, h):
        loose = self.g('objects', h[:2], h[2:])
        if os.path.exists(loose):
            return f'.git/objects/{h[:2]}/{h[2:]}（個別ファイル・圧縮後 {os.path.getsize(loose)} バイト）'
        pdir = self.g('objects', 'pack')
        try:
            for fn in sorted(os.listdir(pdir)):
                if not fn.endswith('.idx'):
                    continue
                key = (fn, os.path.getmtime(os.path.join(pdir, fn)))
                if key not in self.pack_index:
                    with open(os.path.join(pdir, fn), 'rb') as f:
                        out = subprocess.run(['git', 'show-index'], stdin=f, stdout=subprocess.PIPE,
                                             stderr=subprocess.DEVNULL, cwd=self.path).stdout.decode()
                    self.pack_index[key] = {ln.split()[1] for ln in out.splitlines() if len(ln.split()) >= 2}
                if h in self.pack_index[key]:
                    return f'.git/objects/pack/{fn[:-4]}.pack の中（索引は {fn}）'
        except OSError:
            pass
        return '.git/objects/pack/ の packfile の中'

    def detail(self, h):
        if not is_hash(h) or h not in self.cache:
            return {'error': 'そのオブジェクトはありません'}
        t = self.cache[h]['t']
        size = self.cache[h].get('z', 0)
        if t == 'tree':
            body = self.text('cat-file', '-p', h)
        else:
            # 大きなファイルでも先頭だけを読む
            proc = subprocess.Popen(['git', 'cat-file', t, h], cwd=self.path, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            raw = proc.stdout.read(DETAIL_LIMIT + 1)
            proc.stdout.close()
            proc.kill()
            proc.wait()
            if t == 'blob' and b'\0' in raw[:8000]:
                body = f'（バイナリ {size} バイト）'
            else:
                body = raw[:DETAIL_LIMIT].decode('utf-8', 'replace') + ('\n…（省略）' if size > DETAIL_LIMIT else '')
        return {'h': h, 't': t, 'size': size, 'where': self.where(h), 'header': f'{t} {size}\\0', 'body': body}


# ---------------------------------------------------------------- 見出しの付け方
def summarize_rebase(logs):
    """rebase の一連の reflog を1行にまとめる（rebase -i の fixup・squash・reword も扱う）"""
    head = [l['msg'] for l in logs if l['ref'] == 'HEAD' and l['msg']]
    if not any(m.startswith('rebase') for m in head):
        return None
    def body(m): return m.split(': ', 1)[1] if ': ' in m else ''
    picks = [body(m) for m in head if m.startswith(('rebase (pick)', 'rebase -i (pick)'))]
    merged = [m for m in head if m.startswith(('rebase (fixup)', 'rebase (squash)', 'rebase -i (fixup)', 'rebase -i (squash)'))]
    reworded = [body(m) for m in head if m.startswith(('rebase (reword)', 'rebase -i (reword)'))]
    onto = next((l['msg'].split('onto ')[-1][:7] for l in logs if 'rebase (finish)' in l['msg'] and 'onto ' in l['msg']), '') or \
        next((l['new'][:7] for l in logs if l['ref'] == 'HEAD' and l['msg'].startswith(('rebase (start)', 'rebase -i (start)'))), '')
    base = onto or '新しい土台'
    if merged:
        final = next((body(m) for m in reversed(merged) if body(m) and not body(m).startswith('#')), '')
        s = f'rebase -i：コミットをまとめて {base} の上に作り直し（fixup・squash {len(merged)}回' + (f'、結果は「{final}」' if final else '') + '）'
        if picks:
            s += '。ほかに ' + '、'.join(f'「{p}」' for p in picks) + ' を作り直し'
    else:
        s = 'rebase：' + ('、'.join(f'「{p}」' for p in picks + reworded) or 'コミット') + f' を {base} の上に作り直し'
        if reworded:
            s += '（メッセージの書き直しを含む）'
    return s if any('rebase (finish)' in m or 'rebase -i (finish)' in m for m in head) else s + '（途中）'


def label(snap, prev, diff):
    logs = snap['logs']
    s = summarize_rebase(logs)
    if s:
        return s
    out = []
    for l in sorted(logs, key=lambda l: l['ref'] != 'HEAD'):
        m = l['msg']
        if not m:
            continue
        if l['ref'] != 'HEAD':
            if any(m == x or x.endswith(m) for x in out):
                continue
            if l['ref'] == 'refs/stash':
                m = 'stash: ' + m
            elif l['ref'].startswith('refs/tags/') and m.startswith('注釈付きタグ'):
                m = f"タグ {l['ref'][10:]} を作成（git tag -a。時刻は tag オブジェクトから推定）"
            elif not l['ref'].startswith('refs/heads/'):
                m = l['ref'].replace('refs/', '') + ': ' + m
        if not out or out[-1] != m:
            out.append(m)
    # 見出しは reflog の記録そのままにする（日本語の説明は画面側の jaLabel で付ける）
    if out:
        return ' / '.join(dict.fromkeys(out))
    if prev is None:
        return '起動時の状態'
    hints = []
    for r in diff['refs']:
        n, short = r['name'], r['name'].replace('refs/heads/', '').replace('refs/tags/', '').replace('refs/remotes/', '')
        if r['old'] is None and n.startswith('refs/tags/'):
            hints.append(f'タグ {short} を作成（git tag）')
        elif r['new'] is None and n.startswith('refs/tags/'):
            hints.append(f'タグ {short} を削除（git tag -d）')
        elif r['new'] is None and n.startswith('refs/heads/'):
            hints.append(f'ブランチ {short} を削除（git branch -d / -D）')
        elif r['new'] is None and n == 'refs/stash':
            hints.append('refs/stash を削除（git stash pop / drop）')
        elif r['new'] is None and n in SPECIAL_HEADS:
            hints.append(f'{n} が消えた')
        elif r['old'] is None:
            hints.append(f'{n} を作成')
        else:
            hints.append(f'{n} を書き換え')
    if hints:
        return ' / '.join(hints)
    if diff['index'] and not diff['new']:
        return 'インデックスが変わった（git rm --cached / git restore --staged など）'
    if diff['index']:
        return 'インデックスが変わり、オブジェクトが増えた（git add など）'
    if diff['new']:
        return 'オブジェクトだけが増えた（git hash-object -w など）'
    if diff['gone']:
        return 'オブジェクトが削除された（git gc / git prune）'
    if prev.get('packs') is not None and (snap['packs'] != prev['packs'] or snap['loose'] != prev['loose']):
        return '保存形式が変わった（git gc / git repack など）'
    if snap['status'] != prev['status']:
        return 'ワークツリーの状態が変わった（git checkout -- / git restore など。.git/index の更新時刻情報だけが書き換わった）'
    return '変化'


# ---------------------------------------------------------------- 履歴と配信
class Hub:
    """変化の履歴を持ち、接続中のブラウザに配る"""
    COMPARE = ('refs', 'index', 'loose', 'packs', 'status')

    def __init__(self, repo):
        self.repo = repo
        self.history = []        # ブラウザに送る形の履歴
        self.prev = None         # 直前の状態（差分の計算用。必要な項目だけ）
        self.clients = []
        self.lock = threading.Lock()
        self.seq = 0

    @staticmethod
    def diff(snap, prev):
        if prev is None:
            return {'new': [], 'gone': [], 'refs': [], 'index': []}
        refs = [{'name': n, 'old': prev['refs'].get(n), 'new': snap['refs'].get(n)}
                for n in sorted(set(snap['refs']) | set(prev['refs'])) if prev['refs'].get(n) != snap['refs'].get(n)]
        idx = [] if prev.get('past') or snap.get('past') else \
            [{'path': p, 'old': prev['index'].get(p), 'new': snap['index'].get(p)}
             for p in sorted(set(snap['index']) | set(prev['index'])) if prev['index'].get(p) != snap['index'].get(p)]
        return {'new': [h for h in snap['types'] if h not in prev['types']],
                'gone': [h for h in prev['types'] if h not in snap['types']], 'refs': refs, 'index': idx}

    def changed(self, snap):
        p = self.prev
        return p is None or snap.get('past') or snap.get('startup') or set(snap['types']) != set(p['types']) or \
            bool(snap['logs']) or any(snap[k] != p[k] for k in self.COMPARE)

    def add(self, snap):
        with self.lock:
            if not self.changed(snap):
                return
            base = self.prev if self.prev is not None or not snap.get('past') else {'types': {}, 'refs': {}, 'index': {}, 'past': True}
            d = self.diff(snap, base)
            self.seq += 1
            when = snap.get('when')
            tm = time.strftime('%m/%d %H:%M:%S', time.localtime(when)) if when else time.strftime('%H:%M:%S')
            lb = label(snap, self.prev, d) if not snap.get('startup') else '起動時の状態（いまの .git）'
            entry = {'id': self.seq, 'time': tm, 'label': lb, 'diff': d, 'past': bool(snap.get('past'))}
            for k in ('shown', 'reach', 'reflog', 'refs', 'index', 'status', 'logs', 'loose', 'packs',
                      'total', 'commits', 'truncated', 'rebase'):
                entry[k] = snap[k]
            entry['refloc'] = snap.get('refloc')
            self.prev = {k: snap[k] for k in ('types', 'packs') + self.COMPARE}
            self.prev['past'] = bool(snap.get('past'))
            self.history.append(entry)
            del self.history[:-HISTORY_MAX]
            cache = self.repo.cache
            objs = {h: cache[h] for h in snap['shown'] + d['gone'] if h in cache}
            msg = json.dumps({'objs': objs, 'entry': entry}, ensure_ascii=False)
            for q in list(self.clients):
                q.put(msg)

    def state(self):
        with self.lock:
            used = set()
            for e in self.history:
                used.update(e['shown'])
                used.update(e['diff']['gone'])
            cache = self.repo.cache
            return json.dumps({'objs': {h: cache[h] for h in used if h in cache}, 'history': self.history,
                               'repo': self.repo.path, 'gitdir': self.repo.gitdir}, ensure_ascii=False)


def watch(repo, hub, interval, past=True):
    """stat で変化を待ち、落ち着いたら読み直す（起動時は reflog から過去を再構成してから）"""
    snap = repo.snapshot()
    if past:
        try:
            t0 = time.time()
            olds = repo.reconstruct(snap, HISTORY_MAX - 1)
            for o in olds:
                hub.add(o)
            if olds:
                print(f'reflog から過去の {len(olds)} 個の変化を再構成しました（{time.time() - t0:.1f}秒）')
        except Exception as e:
            sys.stderr.write(f'過去の再構成に失敗しました（続行します）: {e!r}\n')
    snap['startup'] = True
    hub.add(snap)
    last = repo.signature()
    pending = None           # 変化に気づいた時刻
    while True:
        time.sleep(interval)
        try:
            sig = repo.signature()
            if sig != last:
                last = sig
                pending = pending or time.time()
                continue
            if pending is None:
                continue
            if repo.locked() and time.time() - pending < LOCK_TIMEOUT:
                continue                       # git の操作の途中
            pending = None
            hub.add(repo.snapshot())
            last = repo.signature()
        except subprocess.CalledProcessError as e:
            pending = pending or time.time()   # 読み直しの途中で状態が変わった。少し待ってやり直す
            sys.stderr.write('読み直しを延期: ' + e.stderr.decode('utf-8', 'replace')[:200].strip() + '\n')
        except Exception as e:                 # 監視は止めない
            sys.stderr.write(f'警告: {e!r}\n')


# ---------------------------------------------------------------- HTTP
def make_handler(repo, hub):
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def send(self, code, body, ctype):
            b = body.encode('utf-8') if isinstance(body, str) else body
            self.send_response(code)
            self.send_header('Content-Type', ctype)
            self.send_header('Content-Length', str(len(b)))
            self.send_header('Cache-Control', 'no-store')
            self.end_headers()
            self.wfile.write(b)

        def do_GET(self):
            u = urlparse(self.path)
            if u.path == '/':
                self.send(200, PAGE, 'text/html; charset=utf-8')
            elif u.path == '/api/state':
                self.send(200, hub.state(), 'application/json; charset=utf-8')
            elif u.path == '/api/object':
                h = (parse_qs(u.query).get('h') or [''])[0]
                try:
                    d = repo.detail(h)
                except Exception as e:
                    d = {'error': str(e)}
                self.send(200, json.dumps(d, ensure_ascii=False), 'application/json; charset=utf-8')
            elif u.path == '/events':
                self.events()
            else:
                self.send(404, 'not found', 'text/plain')

        def events(self):
            self.send_response(200)
            self.send_header('Content-Type', 'text/event-stream')
            self.send_header('Cache-Control', 'no-store')
            self.end_headers()
            q = queue.Queue()
            hub.clients.append(q)
            try:
                self.wfile.write(b'retry: 2000\n\n')
                while True:
                    try:
                        self.wfile.write(('data: ' + q.get(timeout=15) + '\n\n').encode('utf-8'))
                    except queue.Empty:
                        self.wfile.write(b': ping\n\n')
                    self.wfile.flush()
            except OSError:
                pass
            finally:
                if q in hub.clients:
                    hub.clients.remove(q)
    return Handler


def open_browser(url):
    """WSL なら Windows 側のブラウザを開く"""
    try:
        with open('/proc/version') as f:
            wsl = 'microsoft' in f.read().lower()
    except OSError:
        wsl = False
    cands = []
    if wsl:
        if shutil.which('wslview'):
            cands.append(['wslview', url])
        if shutil.which('cmd.exe'):
            cands.append(['cmd.exe', '/c', 'start', '', url])
        if shutil.which('explorer.exe'):
            cands.append(['explorer.exe', url])
    for c in cands:
        try:
            subprocess.Popen(c, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, cwd='/')
            return
        except OSError:
            continue
    try:
        webbrowser.open(url)
    except Exception:
        pass


def main():
    ap = argparse.ArgumentParser(description='Git のオブジェクトの DAG をリアルタイムに描く学習用ツール')
    ap.add_argument('repo', nargs='?', default='.')
    ap.add_argument('--port', type=int, default=8765)
    ap.add_argument('--interval', type=float, default=0.3)
    ap.add_argument('--max-commits', type=int, default=2000)
    ap.add_argument('--history', type=int, default=2000)
    ap.add_argument('--no-past', action='store_true')
    ap.add_argument('--host', default='127.0.0.1')
    ap.add_argument('--no-open', action='store_true')
    a = ap.parse_args()
    global HISTORY_MAX
    HISTORY_MAX = max(10, a.history)
    repo = Repo(a.repo, a.max_commits)
    hub = Hub(repo)
    httpd = None
    for port in range(a.port, a.port + 20):
        try:
            httpd = ThreadingHTTPServer((a.host, port), make_handler(repo, hub))
            break
        except OSError:
            continue
    if httpd is None:
        sys.exit('エラー: 使えるポートが見つかりません')
    httpd.daemon_threads = True
    threading.Thread(target=watch, args=(repo, hub, a.interval, not a.no_past), daemon=True).start()
    url = f'http://localhost:{httpd.server_address[1]}'
    print(f'gitviz: {repo.path} を監視しています（{a.interval}秒ごと）')
    print(f'ブラウザで開く: {url}   （終了は Ctrl+C）')
    if not a.no_open:
        threading.Timer(0.8, open_browser, args=(url,)).start()
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        print('\n終了しました')
        httpd.server_close()


PAGE = r'''@@PAGE@@'''

if __name__ == '__main__':
    main()
