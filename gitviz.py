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


PAGE = r'''<!DOCTYPE html>
<html lang="ja">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>gitviz</title>
<style>
:root{color-scheme:light dark;--bg:light-dark(#ffffff,#141110);--ink:light-dark(#151515,#f1eeea);--mut:light-dark(#66625e,#a39d97);--ac:light-dark(#ff4a1c,#ff6a3f);--sh:light-dark(#d8d8d4,#3a3734);--ln:light-dark(#e3e1dd,#2d2926);--pan:light-dark(#f4f3f0,#1d1916);--mono:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace}
:root[data-theme=light]{color-scheme:light}:root[data-theme=dark]{color-scheme:dark}
*{box-sizing:border-box;min-width:0}
body{margin:0;background:var(--bg);color:var(--ink);font:14px/1.6 "Noto Sans JP","Hiragino Sans","Yu Gothic UI","Meiryo",system-ui,sans-serif}
code,.m{font-family:var(--mono);font-size:.93em;overflow-wrap:anywhere}
button,select{font:inherit;color:inherit}
/* ---- ヘッダー ---- */
header{display:flex;flex-wrap:wrap;gap:8px 16px;align-items:center;padding:8px 16px;border-bottom:2px solid var(--ink);position:sticky;top:0;background:var(--bg);z-index:5}
header h1{font-size:18px;margin:0;font-weight:900}
.repo{color:var(--mut);font-family:var(--mono);font-size:12.5px}
.dot{display:inline-block;width:9px;height:9px;border-radius:50%;background:#2a9d57;margin-right:6px;vertical-align:1px}.dot.off{background:var(--ac)}
.ctl{display:flex;flex-wrap:wrap;align-items:center;gap:6px 14px;margin-left:auto;font-size:13px}
.ctl label{display:inline-flex;gap:6px;align-items:center;cursor:pointer;min-height:32px}
.ctl input[type=checkbox]{width:16px;height:16px;accent-color:var(--ac)}.ctl input[type=range]{width:110px;accent-color:var(--ac)}
.menuw{position:relative}
.hb{display:inline-flex;align-items:center;gap:7px;font-weight:700}.hb .bars{display:inline-grid;gap:3px}.hb .bars i{display:block;width:14px;height:2px;background:currentColor;border-radius:1px}
.hb[aria-expanded=true]{border-color:var(--ink);background:var(--pan)}
.menu{position:absolute;right:0;top:calc(100% + 6px);z-index:30;background:var(--bg);border:1.5px solid var(--ink);border-radius:10px;padding:8px 14px 12px;min-width:270px;display:flex;flex-direction:column;gap:2px;box-shadow:0 10px 30px rgba(0,0,0,.18)}
.menu[hidden]{display:none}
.menu h4{margin:8px 0 2px;font-size:11px;letter-spacing:.04em;color:var(--mut);border-top:1px solid var(--ln);padding-top:8px}.menu h4:first-child{border-top:0;padding-top:0;margin-top:2px}
.menu label{justify-content:flex-start}.menu .btn{align-self:flex-start}
.lesson{border:2px solid var(--ink);border-radius:10px;padding:12px 16px 14px;margin:0 0 10px;background:var(--bg)}
.lesson .lh{display:flex;align-items:center;gap:10px;flex-wrap:wrap}.lesson .no{font:800 13px/1 var(--mono);background:var(--ink);color:var(--bg);border-radius:6px;padding:5px 8px}
.lesson h2{font-size:18px;margin:0;flex:1 1 0;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.lesson .nav{display:flex;gap:6px}
.lesson .body{font-size:14px;line-height:1.75;margin-top:8px;height:var(--gv-lh,210px);min-height:60px;overflow:auto;resize:vertical;padding-right:6px}.lesson .body p{margin:0 0 8px}.lesson .body ul{margin:4px 0 8px;padding-left:1.3em}
.lesson .body .ent{border-left:4px solid var(--ac);background:var(--pan);padding:6px 10px;border-radius:0 6px 6px 0;margin:6px 0 8px}
.lesson .proc{font-size:15px;line-height:1.8;border-left:4px solid var(--ink);padding:4px 0 4px 12px;margin:2px 0 10px}.lesson .proc b{display:inline-block;font-size:12px;background:var(--ink);color:var(--bg);border-radius:4px;padding:1px 7px;margin-right:8px;vertical-align:2px}
.lesson pre{background:var(--pan);border-radius:6px;padding:8px 10px;font:12.5px/1.55 var(--mono);overflow:auto;max-height:220px;margin:6px 0 8px;white-space:pre-wrap;overflow-wrap:anywhere}
.tl .lt{display:block;font-weight:700;color:var(--ink)}
.fh{display:flex;align-items:center;margin:0;min-height:26px}
.fold{background:none;border:0;padding:3px 2px;font:700 12.5px/1.3 "Noto Sans JP",system-ui,sans-serif;color:var(--mut);cursor:pointer;display:inline-flex;gap:6px;align-items:center}
.fold:hover,.fold:focus-visible{color:var(--ink)}.fold::before{content:"▾";display:inline-block;transition:transform .15s}
.fold[aria-expanded=false]::before{transform:rotate(-90deg)}.fold small{font-weight:400}
.folded{display:none!important}
.note .fh{margin:-4px 0 2px}
.sum .raw{margin:0 0 2px;font-size:11.5px;color:var(--mut);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.sum .raw code{font-size:11px}
.btn{background:var(--bg);border:1.5px solid var(--ln);border-radius:6px;font-size:12.5px;padding:3px 10px;cursor:pointer;min-height:32px}.btn:hover{border-color:var(--ink)}
.note{background:var(--pan);border-bottom:1.5px solid var(--ln);padding:10px 16px;font-size:13.5px}
/* ---- レイアウトとサイズ調整 ---- */
.lay{display:grid;grid-template-columns:var(--gv-aw,300px) 8px minmax(0,1fr);min-height:calc(100vh - 56px)}
.vsplit{cursor:col-resize;background:var(--ln);touch-action:none}
.hsplit{height:10px;margin:4px 0;cursor:row-resize;border-radius:4px;background:linear-gradient(var(--ln),var(--ln)) center/60px 4px no-repeat;touch-action:none}
.vsplit:hover,.vsplit.drag,.vsplit:focus-visible{background:var(--ac);outline:none}
.hsplit:hover,.hsplit.drag,.hsplit:focus-visible{background:linear-gradient(var(--ac),var(--ac)) center/100% 4px no-repeat;outline:none}
aside{overflow-y:auto;max-height:calc(100vh - 56px);position:sticky;top:56px}
@media(max-width:900px){.lay{grid-template-columns:1fr}aside{max-height:40vh;position:static}.vsplit{display:none}}
/* ---- 履歴 ---- */
aside h2{font-size:12px;color:var(--mut);margin:12px 14px 6px;font-weight:700}
aside .hint{font-size:11.5px;color:var(--mut);margin:-2px 14px 6px}
.tl{list-style:none;margin:0;padding:0 8px 16px}
.tl button{display:block;width:100%;text-align:left;background:none;border:0;border-radius:6px;padding:8px 10px;cursor:pointer;border-left:3px solid transparent}
.tl button:hover{background:var(--pan)}.tl button.sel{background:var(--pan);border-left-color:var(--ac)}
.tl .tm{font-family:var(--mono);font-size:11.5px;color:var(--mut)}
.tl .lb{display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;font-weight:700;font-size:13px;margin:1px 0 3px}
.chip{display:inline-block;font-size:11px;font-weight:700;padding:1px 7px;border-radius:999px;margin:0 4px 2px 0;background:var(--sh)}.chip.n{background:var(--ac);color:#fff}
/* ---- 要約 ---- */
main{padding:14px 18px 40px}
.sum{height:var(--gv-sh,236px);overflow:hidden;display:flex;flex-direction:column}
.sum h2{font-size:20px;margin:0 0 2px;font-weight:900;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.sum .meta{color:var(--mut);font-size:13px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.cols{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:12px;margin-top:12px;flex:1;min-height:0}
.cols>div{background:var(--pan);border-radius:8px;padding:10px 12px;height:100%;overflow:auto}
.cols h3{margin:0 0 6px;font-size:12px;color:var(--mut)}
.cols ul{list-style:none;margin:0;padding:0;font-size:13px}.cols li{padding:2px 0;overflow-wrap:anywhere}.none{color:var(--mut)}
@media(max-width:1100px){.sum{height:auto;overflow:visible}.cols{grid-template-columns:1fr}.cols>div{height:auto;max-height:140px}}
.ty{display:inline-block;font:700 11px/1 "Noto Sans JP",sans-serif;padding:3px 6px;border-radius:4px;margin-right:5px;vertical-align:1px}
.ty.commit{background:var(--ink);color:var(--bg)}.ty.tree{border:1.5px solid var(--ink);padding:2px 5px}.ty.blob{background:var(--sh)}.ty.tag{border:1.5px dashed var(--ink);padding:2px 5px}
.hx{font-family:var(--mono);font-weight:700}
.empty{color:var(--mut);padding:40px 0}
/* ---- 凡例と説明 ---- */
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;font-size:12px;color:var(--mut);margin:6px 0}
.legend span{display:inline-flex;align-items:center;gap:6px}.legend i{display:inline-block;width:24px;height:13px;border-radius:3px}
.info{font-size:13.5px;margin:6px 2px;height:3.2em;overflow:hidden}
.info .back{background:none;border:1.5px solid var(--ink);border-radius:6px;font-size:12.5px;padding:1px 10px;margin-left:8px;cursor:pointer}
/* ---- グラフ ---- */
.dagwrap{overflow:auto;border:1.5px solid var(--ln);border-radius:8px;height:var(--gv-dh,calc(100vh - 440px));min-height:160px}
.dag{display:block}
.dag .chd{font-size:12px;font-weight:700;fill:var(--mut)}
.dag .ed{fill:none;stroke:var(--mut);stroke-width:1.2;opacity:.16}
.dag .ed.on{opacity:.95;stroke:var(--ink);stroke-width:1.5}
.dag .ed.in{opacity:1;stroke:var(--ac);stroke-width:2.6}.dag .ed.out{opacity:1;stroke:var(--ink);stroke-width:2.2}
.dag .ed.pa{stroke-dasharray:none;stroke:var(--ink);stroke-width:1.8;opacity:.55}.dag .ed.pa.on{opacity:1;stroke-width:2.2}
.dag .nd .dot{fill:var(--ink);stroke:var(--bg);stroke-width:2}.dag .nd .tick{stroke:var(--ln);stroke-width:1.2}
.dag .nd.n-new .dot{fill:var(--ac)}.dag .nd.n-ur .dot,.dag .nd.n-rl .dot{fill:var(--bg);stroke:var(--mut);stroke-dasharray:2 2;stroke-width:1.6}
.dag .nd.n-sel .dot{stroke:var(--ac);stroke-width:3}.dag.snapmode .nd.in-snap .dot{fill:var(--ink)}
.dag .ed.hid{opacity:0}
.dag .nd{cursor:pointer}.dag .nd rect{fill:var(--pan);stroke:var(--ln);stroke-width:1.2}
.dag .nd text{font-size:12px;fill:var(--ink)}.dag .nd .h{font-family:var(--mono);font-weight:700}
.dag .nd.dim{opacity:.38}
.dag .nd.n-new rect{fill:var(--ac);stroke:var(--ac)}.dag .nd.n-new text{fill:#fff}
.dag .nd.n-rl rect{fill:var(--bg);stroke:var(--mut);stroke-dasharray:4 3}
.dag .nd.n-ur rect{fill:var(--bg);stroke:var(--mut);stroke-dasharray:1 3}.dag .nd.n-ur text{fill:var(--mut)}
.dag .nd.n-ix rect{stroke:var(--ink);stroke-dasharray:1.5 2.5;stroke-width:1.8}
.dag .nd.n-sel rect{stroke:var(--ink);stroke-width:2.8}
.dag .nd.hov rect,.dag .nd.pick rect{stroke:var(--ac);stroke-width:2.8}.dag .nd.n-new.hov rect,.dag .nd.n-new.pick rect{stroke:var(--ink)}
/* コミットを選んだとき（そのコミット時点のスナップショットだけを塗る） */
.dag.snapmode .nd rect{fill:var(--pan)!important;stroke:var(--ln)!important;stroke-dasharray:none!important;stroke-width:1.2}
.dag.snapmode .nd text{fill:var(--ink)!important}
.dag.snapmode .nd.off{opacity:.22}
.dag.snapmode .nd.in-snap rect{fill:var(--ink)!important;stroke:var(--ink)!important}.dag.snapmode .nd.in-snap text{fill:var(--bg)!important}
.dag.snapmode .nd.n-sel rect{stroke:var(--ac)!important;stroke-width:3.2!important}
.dag.snapmode .nd.hov rect{stroke:var(--ac)!important;stroke-width:2.8}
.dag .lbl{cursor:pointer}.dag .lbl text{font-size:11px;font-weight:700;font-family:var(--mono)}.dag .lbl rect{stroke-width:1.4}
.dag .rl{stroke:var(--mut);stroke-width:1.3;fill:none}.dag .rl.hd{stroke:var(--ac);stroke-width:1.6}.dag .mk{fill:var(--mut)}
.dag .rl.lit{stroke:var(--ac);stroke-width:2.4}.dag .lbl.lit rect{stroke:var(--ac)!important;stroke-width:2.6}
.dag .lb-b rect{fill:var(--ink);stroke:var(--ink)}.dag .lb-b text{fill:var(--bg)}
.dag .lb-r rect{fill:var(--bg);stroke:var(--ink)}.dag .lb-r text{fill:var(--ink)}
.dag .lb-t rect{fill:var(--bg);stroke:var(--ink);stroke-dasharray:3 2}.dag .lb-t text{fill:var(--ink)}
.dag .lb-s rect{fill:var(--sh);stroke:var(--sh)}.dag .lb-s text{fill:var(--ink)}
.dag .lb-h rect{fill:var(--ac);stroke:var(--ac)}.dag .lb-h text{fill:#fff}
.dag .lb-x rect{fill:var(--bg);stroke:var(--mut);stroke-dasharray:2 2}.dag .lb-x text{fill:var(--mut)}
/* ---- オブジェクトの実体 ---- */
.detail{margin-top:10px;border:2px solid var(--ink);border-radius:8px;padding:10px 14px}
.detail h3{margin:0 0 4px;font-size:15px}
.detail dl{display:grid;grid-template-columns:7em minmax(0,1fr);gap:2px 10px;margin:6px 0;font-size:13px}.detail dt{font-weight:700;color:var(--mut)}.detail dd{margin:0}.detail dd small{display:block;color:var(--mut);font-size:12px;line-height:1.5;margin-top:2px}
.detail pre{background:var(--pan);border-radius:6px;padding:10px 12px;font:12.5px/1.55 var(--mono);overflow:auto;height:var(--gv-deth,220px);min-height:60px;resize:vertical;margin:6px 0 0;white-space:pre-wrap;overflow-wrap:anywhere}
.detail .x{float:right}
</style>
</head>
<body>
<header>
<h1>gitviz</h1><span class="repo" id="repo"></span><span id="conn"><span class="dot off"></span>接続中…</span>
<div class="ctl">
<label id="followL"><input type="checkbox" id="follow" checked>最新に追従</label>
<div class="menuw">
<button type="button" id="menubtn" class="btn hb" aria-haspopup="true" aria-expanded="false" aria-controls="menu" title="設定"><span class="bars" aria-hidden="true"><i></i><i></i><i></i></span>設定</button>
<div class="menu" id="menu" role="group" aria-label="設定" hidden>
<h4>拡大・表示</h4>
<label>拡大率 <input type="range" id="zoom" min="40" max="150" step="5" value="100"><span id="zv" class="m" style="min-width:4em">自動</span></label>
<label><input type="checkbox" id="fit" checked>幅に合わせる</label>
<label title="新しい順にこの数だけコミットを描き、そこから辿れる tree と blob を表示する">表示コミット数 <input type="number" id="maxc" min="5" max="2000" step="5" value="60" class="btn" style="width:76px"></label>
<label>配色 <select id="theme" class="btn"><option value="">自動</option><option value="light">ライト</option><option value="dark">ダーク</option></select></label>
<h4>グラフ</h4>
<label title="オフのときは、選んでいるコミットの線と、カーソルを乗せたノードの線だけを描く"><input type="checkbox" id="alledges">すべての線</label>
<label title="オン：分岐の線は親のすぐ下で子の列に移り、子の列を下りる（線が重なりにくい）。オフ：子のすぐ手前で曲がる（以前の描き方）"><input type="checkbox" id="tidy" checked>列を見やすく</label>
<label><input type="checkbox" id="blobs" checked>blob を表示</label>
<label><input type="checkbox" id="unreach" checked>辿れないものも表示</label>
<h4>動き</h4>
<label title="変化を、Git が書く順（tree・blob → commit → 参照）に動かして見せる。OS の「視差効果を減らす」がオンのときは動かさない"><input type="checkbox" id="anim" checked>滑らかに遷移</label>
<h4>レイアウト</h4>
<button type="button" id="resetsz" class="btn">サイズを戻す</button>
</div>
</div>
</div>
</header>
<div class="note" id="note" hidden></div>
<div class="lay">
<aside><h2>変化の履歴（新しい順）</h2><p class="hint">「過去」は起動時に reflog から再構成した分、それ以外は起動後に検知した分</p><ul class="tl" id="tl"></ul></aside>
<div class="vsplit" id="sp-a" role="separator" aria-orientation="vertical" aria-label="履歴欄の幅" tabindex="0" title="ドラッグで履歴欄の幅を変更"></div>
<main>
<section id="lesson" class="lesson" hidden aria-live="polite"></section>
<section id="sum" class="sum"><p class="empty">リポジトリを読み込んでいます…</p></section>
<div class="hsplit" id="sp-s" role="separator" aria-orientation="horizontal" aria-label="要約欄の高さ" tabindex="0" title="ドラッグで要約欄の高さを変更"></div>
<div class="legend">
<span><i style="background:var(--ac)"></i>この変化で増えたオブジェクト／書き換わった参照</span>
<span><i style="border:2.6px solid var(--ink)"></i>選んでいるコミット</span>
<span><i style="background:var(--ink)"></i>コミットを選んだとき：そのコミット時点のノード</span>
<span><i style="border:1.5px dashed var(--mut)"></i>reflog だけが覚えている</span>
<span><i style="border:1.5px dotted var(--mut)"></i>どこからも辿れない</span>
<span><i style="border:1.8px dotted var(--ink);background:var(--pan)"></i>インデックスだけが指す</span>
<span><b style="color:var(--ac)">HEAD</b> → <b>main</b> → コミット：参照ファイルが指す先（札をクリックで実体）</span>
<span>一度描いたノードは位置が変わりません（新しいものは各列の下に追加）</span>
<span>左の縦線（列）は見やすくするための並べ方で、Git のデータにはありません。コミットはどのブランチにも属さず、ブランチは先端の1個を指すだけです</span>
</div>
<p class="info" id="info"></p>
<div id="dag"></div>
<div class="hsplit" id="sp-d" role="separator" aria-orientation="horizontal" aria-label="グラフの高さ" tabindex="0" title="ドラッグでグラフの高さを変更"></div>
<div class="detail" id="detail" hidden></div>
</main>
</div>
<script>
{
'use strict';
// ================================================================ 小道具
const $=id=>document.getElementById(id);
const esc=s=>String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const s7=h=>h?String(h).slice(0,7):'';
const trunc=(s,n)=>{s=String(s||'');return s.length>n?s.slice(0,n-1)+'…':s;};
const refVal=v=>v==null?'（なし）':(String(v).startsWith('ref:')?esc(v):s7(v));
const store={get(k){try{return localStorage.getItem(k);}catch(_){return null;}},set(k,v){try{localStorage.setItem(k,v);}catch(_){}},del(k){try{localStorage.removeItem(k);}catch(_){}}};
const SPECIAL=['ORIG_HEAD','MERGE_HEAD','CHERRY_PICK_HEAD','REVERT_HEAD','FETCH_HEAD'];
const SAMPLE=(()=>{const el=$('sample');return el?JSON.parse(el.textContent):null;})();

// ================================================================ 状態
const O={};                 // ハッシュ -> オブジェクト（t, e / tree, p, s, ts / o, n）
let H=[];                   // 変化の履歴
const S={cur:null,selC:null,snap:null,pick:null};   // 表示中の変化・選択中のコミット・スナップショット表示・クリックしたノード
const opt={blobs:true,unreach:true,fit:true,zoom:1,alledges:false,maxc:60,tidy:true,anim:true};
const entry=()=>H.find(x=>x.id===S.cur);

// ================================================================ オブジェクトの関係
function topo(cs){          // 子が親より先に来る順（新しい順）
  const set=new Set(cs),kids={};cs.forEach(c=>kids[c]=0);
  cs.forEach(c=>(O[c].p||[]).forEach(p=>{if(set.has(p))kids[p]++;}));
  const res=[],rem=new Set(cs);
  while(rem.size){let b=null;
    for(const c of rem){if(kids[c]!==0)continue;if(!b||O[c].ts>O[b].ts||(O[c].ts===O[b].ts&&c>b))b=c;}
    if(!b)b=[...rem][0];res.push(b);rem.delete(b);(O[b].p||[]).forEach(p=>{if(set.has(p))kids[p]--;});}
  return res;}
function headCommit(refs){let v=refs.HEAD,g=0;while(v&&v.startsWith('ref: ')&&g++<6)v=refs[v.slice(5)];return v&&O[v]&&O[v].t==='tag'?O[v].o:v;}
const PC={};                // コミット -> {オブジェクト: そのコミットでのパス}（名前は親の tree にあるので、コミットごとに違いうる）
function pathsIn(c){
  if(PC[c])return PC[c];const m={};
  const go=(t,pre)=>{if(!O[t]||O[t].t!=='tree')return;if(!(t in m))m[t]=pre||'/';
    for(const [n,ty,h] of O[t].e){const q=pre+n+(ty==='tree'?'/':'');if(!(h in m))m[h]=q;if(ty==='tree')go(h,q);}};
  if(O[c]&&O[c].tree)go(O[c].tree,'');return PC[c]=m;}
function namesOf(h,commits){const by={};commits.forEach(c=>{const p=pathsIn(c)[h];if(p)(by[p]=by[p]||[]).push(c);});return by;}
function closure(c){const R=new Set([c]);
  const go=t=>{if(!O[t]||R.has(t))return;R.add(t);if(O[t].t==='tree')O[t].e.forEach(([n,ty,h])=>{if(ty==='tree')go(h);else R.add(h);});};
  if(O[c]&&O[c].tree)go(O[c].tree);return R;}
// コミット h を「先端から親を辿って」含む参照の一覧（コミットはブランチに属さない。ブランチは先端の1個を指すだけ）
const ANC={};
function reachRefs(h,e){
  const key=e.id;if(!ANC[key]){const m={};
    const tip=v=>{let g=0;while(v&&O[v]&&O[v].t==='tag'&&g++<8)v=O[v].o;return v;};
    Object.entries(e.refs).forEach(([n,v])=>{if(String(v).startsWith('ref:'))return;
      if(!(n==='HEAD'||n.startsWith('refs/heads/')||n.startsWith('refs/remotes/')||n.startsWith('refs/tags/')))return;
      const R=new Set(),st=[tip(v)];while(st.length){const c=st.pop();if(!c||R.has(c)||!O[c]||O[c].t!=='commit')continue;R.add(c);(O[c].p||[]).forEach(q=>st.push(q));}
      m[n]=R;});
    Object.keys(ANC).forEach(k=>delete ANC[k]);ANC[key]=m;}
  const short=n=>n==='HEAD'?'HEAD（detached）':n.replace(/^refs\/(heads|remotes)\//,'').replace(/^refs\/tags\//,'タグ ');
  return Object.entries(ANC[key]).filter(([,R])=>R.has(h)).map(([n])=>short(n));}
function labels(refs){      // コミット（またはタグ）-> そこを指す参照の札。並びは「その他…、HEAD、HEAD が指すブランチ」（右ほどコミットに近い）
  const m={},head=refs.HEAD||'',hb=head.startsWith('ref: ')?head.slice(5):null;
  const add=(h,item)=>{if(h&&!String(h).startsWith('ref:'))(m[h]=m[h]||[]).push(item);};
  Object.entries(refs).forEach(([n,v])=>{
    if(n==='HEAD')return;
    if(SPECIAL.includes(n)){add(v,{t:n,c:'lb-x',ref:n});return;}
    if(n.endsWith('/HEAD')&&String(v).startsWith('ref:'))return;
    const t=n.replace(/^refs\/(heads|remotes|tags)\//,'').replace(/^refs\//,'');
    const c=n.startsWith('refs/heads/')?'lb-b':n.startsWith('refs/remotes/')?'lb-r':n.startsWith('refs/tags/')?'lb-t':'lb-s';
    add(v,{t,c,ref:n,cur:n===hb});});
  if(hb){if(refs[hb])add(refs[hb],{t:'HEAD',c:'lb-h',ref:'HEAD',head:true});}
  else if(head)add(head,{t:'HEAD',c:'lb-h',ref:'HEAD',head:true,detached:true});
  const rank=l=>l.cur?3:l.head?2:1;
  Object.values(m).forEach(ls=>ls.sort((a,b)=>rank(a)-rank(b)));
  return m;}
const pillW=t=>Math.round(t.length*6.9+14);
const LBW_MAX=380,GAP_HEAD=20;
const rowWidth=ls=>ls.reduce((a,l,i)=>a+pillW(l.t)+(l.head&&ls[i+1]&&ls[i+1].cur?GAP_HEAD:6),0)+12;
function fitLabels(ls){     // 欄に収まらない分は左から「+N」にまとめる（HEAD とそのブランチは必ず残す）
  const out=ls.slice();const hid=[];
  while(out.length>1&&rowWidth(out)>LBW_MAX-40&&!(out[0].head||out[0].cur))hid.push(out.shift());
  if(hid.length)out.unshift({t:`+${hid.length}`,c:'lb-s',ref:'',more:hid});
  return out;}
function refLoc(n,e){
  if(n==='HEAD'||SPECIAL.includes(n))return `.git/${n}`;
  if(e.refloc&&e.refloc[n])return e.refloc[n]==='packed'?'.git/packed-refs の1行':`.git/${n}`;
  return e.past?'（過去の再構成のため不明）':`.git/${n}（または .git/packed-refs の1行）`;}
function refChain(n,e){     // 参照を辿る：[{name, value}] … 最後はオブジェクト
  const out=[];let cur=n,g=0;
  while(cur&&g++<6){const v=e.refs[cur];if(v==null)break;out.push({name:cur,value:v});
    if(String(v).startsWith('ref: '))cur=v.slice(5);else break;}
  return out;}
function refMeaning(n,e){
  const v=e.refs[n]||'',hb=(e.refs.HEAD||'').startsWith('ref: ')?e.refs.HEAD.slice(5):null;
  if(n==='HEAD')return v.startsWith('ref: ')?`「今いるブランチは ${esc(v.slice(16)||v.slice(5))}」という意味。コミットすると、ここに書かれたブランチのファイルが新しいハッシュで上書きされる。`:'ハッシュが直接入っている（detached HEAD）。この状態でコミットすると HEAD だけが進み、どのブランチも動かない。';
  if(n.startsWith('refs/heads/'))return n===hb?'今 HEAD が指しているブランチ。コミットするたびに、このファイルが新しいコミットのハッシュで上書きされる。':'今は HEAD が指していないので、コミットしてもこのファイルは書き換わらない（switch でこのブランチに移ると動くようになる）。';
  if(n.startsWith('refs/tags/'))return (O[v]&&O[v].t==='tag'?'注釈付きタグ：tag オブジェクトのハッシュが書かれている。':'軽量タグ：コミットのハッシュが直接書かれている。')+'タグは自分で付け直さない限り動かない目印。';
  if(n.startsWith('refs/remotes/'))return '最後に fetch・push したときの、相手側のブランチの位置の記録。自分のコミットでは動かない。';
  if(n==='ORIG_HEAD')return 'merge・reset・rebase・stash が、HEAD を大きく動かす直前の位置を書いておく退避場所。git reset --hard ORIG_HEAD で操作を取り消せる。1つしか覚えない。';
  if(n==='MERGE_HEAD')return 'コンフリクトで止まっているマージの相手。解決して commit すると2つ目の親になる。';
  if(n==='FETCH_HEAD')return '直前の fetch で取ってきたブランチの先端。';
  if(n==='refs/stash')return 'git stash で退避した変更（WIP コミット）のハッシュ。';
  return '';}
function describeRef(n,e){
  const ch=refChain(n,e);if(!ch.length)return '';
  let s=ch.map(x=>`<b>${esc(x.name==='HEAD'?'HEAD':x.name.replace(/^refs\/(heads|remotes|tags)\//,''))}</b>（実体 <code>${esc(refLoc(x.name,e))}</code>）の中身は <code>${esc(String(x.value).startsWith('ref:')?x.value:s7(x.value)+'…')}</code>`).join(' → ');
  const last=ch[ch.length-1].value;const o=O[last];
  if(o&&o.t==='tag')s+=` → tag オブジェクト（${esc(o.n)}）→ commit <b class="m">${s7(o.o)}</b>「${esc((O[o.o]||{}).s||'')}」`;
  else if(o&&o.t==='commit')s+=` → commit「${esc(o.s)}」`;
  return s+'。 '+refMeaning(n,e)+' クリックで実体を表示。';}
// ================================================================ 全履歴で共通の配置（一度置いたノードは動かさない。上が古く、下に追加）
const GP={},ROWS={},GPATH={},GDEPTH={},LAID=new Set();let GMAXD=0,GLBW=100;
// CONF：コミットから辿って深さが確かめられたもの。GUESS：コミットから辿れないときに推定した深さ・名前（あとで確かめられたら直す）
const CONF=new Set(),GUESS=new Set();
// レーン（コミットを描く縦の列）：ブランチごとに1本。一度決めたら変えない
const LANE={},LANE_OF={},LANE_TIP=[],HASCHILD=new Set();let NLANES=0;
const refKey=n=>n.startsWith('refs/heads/')?n.slice(11):n.startsWith('refs/remotes/')?n.split('/').slice(3).join('/'):null;
function layoutEntry(e){
  if(LAID.has(e.id))return;LAID.add(e.id);
  const shown=e.shown.filter(h=>O[h]),commits=shown.filter(h=>O[h].t==='commit'),old=topo(commits).reverse();
  // コミットのルート tree から辿った深さが正しい深さ。初めて確かめられたときに、推定の値を上書きする
  const walk=(t,pre,d)=>{if(!O[t]||O[t].t!=='tree'||CONF.has(t))return;CONF.add(t);GUESS.delete(t);GPATH[t]=pre||'/';GDEPTH[t]=d;
    for(const [n,ty,h] of O[t].e){if(ty==='tree')walk(h,pre+n+'/',d+1);else if(!(h in GPATH)||GUESS.has(h)){GPATH[h]=pre+n;GUESS.delete(h);}}};
  old.forEach(c=>walk(O[c].tree,'',0));
  // コミットから辿れない tree（merge の途中で commit より先に書かれた tree、write-tree で作った tree など）は、
  // ほかの tree に含まれていない一番上の tree を深さ0として推定する
  const guess=(t,pre,d)=>{if(!O[t]||O[t].t!=='tree'||t in GDEPTH)return;GUESS.add(t);GPATH[t]=pre||'/';GDEPTH[t]=d;
    for(const [n,ty,h] of O[t].e){if(ty==='tree')guess(h,pre+n+'/',d+1);else if(!(h in GPATH)){GPATH[h]=pre+n;GUESS.add(h);}}};
  const sub=new Set();shown.forEach(h=>{if(O[h].t==='tree')O[h].e.forEach(([,ty,c])=>{if(ty==='tree')sub.add(c);});});
  shown.forEach(h=>{if(O[h].t==='tree'&&!(h in GDEPTH)&&!sub.has(h))guess(h,'',0);});
  for(const [p,h] of Object.entries(e.index||{}))if(!(h in GPATH))GPATH[h]=p.replace(/  \[stage \d\]$/,'');
  shown.forEach(h=>{if(O[h].t==='tree')GMAXD=Math.max(GMAXD,Math.min(7,GDEPTH[h]||0));});
  const key=h=>{const t=O[h].t;return t==='commit'||t==='tag'?'c':t==='blob'?'b':'t'+Math.min(7,GDEPTH[h]||0);};
  // 一度置いたノードは動かさない。ただし推定の深さで置いた tree は、本当の深さが分かって列が違えば、正しい列の下に置き直す
  const place=h=>{if(!O[h])return;const k=key(h);
    if(h in GP){if(!(GP[h].prov&&CONF.has(h)))return;delete GP[h].prov;if(GP[h].k===k)return;}
    ROWS[k]=ROWS[k]||0;GP[h]={k,r:ROWS[k]++};if(O[h].t==='tree'&&!CONF.has(h))GP[h].prov=true;};
  const seen=new Set();
  const visit=t=>{if(!O[t]||seen.has(t))return;seen.add(t);place(t);if(O[t].t==='tree')O[t].e.forEach(([n,ty,h])=>{if(ty==='tree')visit(h);else place(h);});};
  old.forEach(c=>{shown.filter(t=>O[t].t==='tag'&&O[t].o===c).forEach(place);place(c);visit(O[c].tree);});
  const ord={commit:0,tag:1,tree:2,blob:3};
  shown.filter(h=>!(h in GP)).sort((a,b)=>ord[O[a].t]-ord[O[b].t]).forEach(place);
  // ブランチの先端から最初の親を辿り、まだレーンのないコミットをそのブランチのものとする
  const owner={},head=e.refs.HEAD||'',hb=head.startsWith('ref: ')?head.slice(5):null;
  const names=Object.keys(e.refs).filter(n=>refKey(n)&&!String(e.refs[n]).startsWith('ref:')).sort((a,b)=>(b===hb)-(a===hb)||(a.startsWith('refs/heads/')?0:1)-(b.startsWith('refs/heads/')?0:1));
  names.forEach(n=>{const k=refKey(n);let c=e.refs[n],g=0;
    while(c&&O[c]&&O[c].t==='commit'&&!(c in LANE)&&!(c in owner)&&g++<100000){owner[c]=k;c=(O[c].p||[])[0];}});
  const isStash=c=>/^(WIP on|index on|On) /.test(O[c].s||'');
  const live=new Set(names.map(refKey));Object.keys(LANE_OF).forEach(k=>{if(!live.has(k))delete LANE_OF[k];});   // 消えたブランチのレーンは手放す
  const reachNow=new Set(e.reach);
  const branchLanes=()=>new Set(Object.values(LANE_OF));
  const dead=t=>!t||!reachNow.has(t)||HASCHILD.has(t);       // 先端が辿れない（捨てられた）か、すでに合流済み
  // 使える列：どのブランチも使っておらず、先端が捨てられたか合流済みで、その線が親の行より上で終わっているもの
  // （親のすぐ下で横に出て列を下りるので、親より下に古い線が残っている列は使わない）
  const rowOf=t=>t&&GP[t]?GP[t].r:-1;
  const newLane=pr=>{const used=branchLanes();for(let L=0;L<NLANES;L++)if(!used.has(L)&&dead(LANE_TIP[L])&&rowOf(LANE_TIP[L])<=pr)return L;return NLANES++;};
  old.forEach(c=>{if(c in LANE)return;let L;const k=owner[c],p=(O[c].p||[])[0],pr=p in GP?GP[p].r:-1;
    if(k&&!isStash(c)){
      if(k in LANE_OF){L=LANE_OF[k];
        // 列の今の先端につながらず、その線が親より下まで伸びている（rebase で付け替わった等）なら、別の列に移す
        const t=LANE_TIP[L];if(t&&t!==p&&rowOf(t)>pr&&LANE[p]!==L){delete LANE_OF[k];L=newLane(pr);LANE_OF[k]=L;}}
      else{L=newLane(pr);LANE_OF[k]=L;}}
    else{
      if(!isStash(c)&&p in LANE&&LANE_TIP[LANE[p]]===p&&!branchLanes().has(LANE[p]))L=LANE[p];else L=newLane(pr);}
    LANE[c]=L;LANE_TIP[L]=c;(O[c].p||[]).forEach(q=>HASCHILD.add(q));});
  Object.values(labels(e.refs)).forEach(ls=>{GLBW=Math.min(LBW_MAX,Math.max(GLBW,rowWidth(fitLabels(ls))+8));});
}
const CW=i=>i===0?210:150,GAP=30,RH=30,NH=24,TOP=40;
const laneW=()=>NLANES>10?10:18,laneArea=()=>Math.max(1,NLANES)*laneW()+22;
function build(e){
  H.forEach(layoutEntry);
  const reach=new Set(e.reach),relog=new Set(e.reflog),idxv=new Set(Object.values(e.index||{}));
  let all=e.shown.filter(h=>O[h]&&GP[h]);
  const cs=all.filter(h=>O[h].t==='commit');let cut=0;
  if(cs.length>opt.maxc){             // 新しい順に maxc 個のコミットと、そこから辿れるものだけ
    const keep=new Set(cs.sort((a,b)=>O[b].ts-O[a].ts).slice(0,opt.maxc));const vis=new Set();
    keep.forEach(c=>closure(c).forEach(h=>vis.add(h)));
    all.forEach(h=>{const o=O[h];if(o.t==='tag'&&vis.has(o.o))vis.add(h);});
    Object.values(e.index||{}).forEach(h=>vis.add(h));
    cut=cs.length-opt.maxc;all=all.filter(h=>vis.has(h));}
  if(!opt.unreach)all=all.filter(h=>reach.has(h)||idxv.has(h));
  if(!opt.blobs)all=all.filter(h=>O[h].t!=='blob');
  const NC=1+(GMAXD+1)+(opt.blobs?1:0);
  const colIdx=k=>k==='c'?0:k==='b'?NC-1:1+Math.min(GMAXD,+k.slice(1));
  const LX0=GLBW+16,XS=[GLBW+laneArea()+10];for(let i=1;i<NC;i++)XS[i]=XS[i-1]+CW(i-1)+GAP;
  const W=XS[NC-1]+CW(NC-1)+10;
  const pos={};all.forEach(h=>{const g=GP[h],k=colIdx(g.k);pos[h]={x:XS[k],y:TOP+g.r*RH,w:CW(k)};if(h in LANE)pos[h].lx=LX0+LANE[h]*laneW();});
  const maxR=Math.max(0,...Object.entries(ROWS).filter(([k])=>k!=='b'||opt.blobs).map(([,n])=>n));
  const E=[];
  all.forEach(h=>{const o=O[h];
    if(o.t==='commit'){if(pos[o.tree])E.push({f:h,t:o.tree,k:'c'});(o.p||[]).forEach(p=>{if(pos[p])E.push({f:h,t:p,k:'p'});});}
    else if(o.t==='tree')o.e.forEach(([n,ty,c])=>{if(pos[c])E.push({f:h,t:c,k:'t'});});
    else if(o.t==='tag'&&pos[o.o])E.push({f:h,t:o.o,k:'p'});});
  // 線の出入り口をノードの縁でずらす（同じ点に重ならないように）
  const outs={},ins={};E.forEach((x,i)=>{if(x.k==='p')return;(outs[x.f]=outs[x.f]||[]).push(i);(ins[x.t]=ins[x.t]||[]).push(i);});
  const spread=(list,key,side)=>{list.sort((a,b)=>pos[E[a][key]].y-pos[E[b][key]].y);const n=list.length,gap=Math.min(4,(NH-6)/Math.max(1,n-1));
    list.forEach((i,j)=>{E[i][side]=(j-(n-1)/2)*gap;});};
  Object.values(outs).forEach(l=>spread(l,'t','oy'));Object.values(ins).forEach(l=>spread(l,'f','iy'));
  const heads=['commit（上が古い・下が新しい）','ルートの tree（/）'];for(let d=1;d<=GMAXD;d++)heads.push(`${d}階層目の tree`);if(opt.blobs)heads.push('blob（ファイルの中身）');
  return {all,reach,relog,idxv,pos,E,W,H:TOP+maxR*RH+10,XS,LX0,heads,commits:all.filter(h=>O[h].t==='commit'),labels:labels(e.refs),cut};}

// ================================================================ グラフの描画
function edgePath(e,M){const a=M.pos[e.f],b=M.pos[e.t];
  if(e.k==='p'){            // 子（下）から親（上）への線
    const cx=a.lx!=null?a.lx:a.x,cy=a.y+NH/2,px=b.lx!=null?b.lx:b.x,py=b.y+NH/2;
    if(a.lx==null)return `M${a.x} ${cy}C${a.x-14} ${cy} ${px+10} ${py} ${px} ${py}`;   // tag → commit
    // どの描き方も「子 → 直線 → 曲線 → 直線 → 親」の同じ命令の並びにそろえる（切り替えのとき形を変えながら移れるように）
    const P=(y1,c1,c2,y2,x1,x2)=>`M${cx} ${cy}L${x1} ${y1}C${c1[0]} ${c1[1]} ${c2[0]} ${c2[1]} ${x2} ${y2}L${px} ${py}`;
    if(Math.abs(cx-px)<1)return P(cy,[cx,cy],[px,py],py,cx,px);                       // 同じ列：縦線
    if(!opt.tidy){            // 以前の描き方：子のすぐ手前で曲がり、親の列を上っていく
      const bend=Math.max(py,cy-RH);return P(cy,[cx,bend+RH*0.1],[px,bend+RH*0.4],bend,cx,px);}
    if((O[e.f].p||[])[0]===e.t){   // 分岐（1つ目の親が別の列）：親のすぐ下で子の列に移り、子の列を下りる
      const y2=Math.min(cy,py+RH);return P(y2,[cx,y2-RH*0.55],[px,py+RH*0.55],py,cx,px);}
    // 合流（2つ目以降の親）：親の列を下りてきて、merge の commit の行で入る
    const y1=Math.max(py,cy-RH);return P(cy,[cx,cy-RH*0.15],[px,y1+RH*0.55],y1,cx,px);}
  const x1=a.x+a.w,y1=a.y+NH/2+(e.oy||0),x2=b.x,y2=b.y+NH/2+(e.iy||0),dx=Math.max(24,(x2-x1)*0.45);return `M${x1} ${y1}C${x1+dx} ${y1} ${x2-dx} ${y2} ${x2} ${y2}`;}
function shortName(o,p){if(!p)return '';return o.t==='tree'?trunc(p,16):trunc(p.replace(/\/$/,'').split('/').pop(),15);}
function nodeName(h,M){const o=O[h];
  if(o.t==='commit')return trunc(o.s,12);if(o.t==='tag')return 'tag '+o.n;
  if(S.selC){const p=pathsIn(S.selC)[h];if(p)return shortName(o,p);}
  const names=Object.keys(namesOf(h,M.commits));
  if(names.length>1)return shortName(o,names[names.length-1])+' 他';
  return shortName(o,names[0]||GPATH[h]||'');}
function render(e){
  const prevSnap=snapshotDag($('dag').querySelector('svg.dag')),staged=!!prevSnap&&render.lastId!=null&&render.lastId!==e.id;render.lastId=e.id;
  const M=build(e),newset=new Set(e.diff.new);
  if(S.snap&&!M.pos[S.snap])S.snap=null;
  if(S.snap)S.selC=S.snap;
  if(!S.selC||!M.pos[S.selC])S.selC=headCommit(e.refs);
  if(S.selC&&!M.pos[S.selC])S.selC=null;
  let svg=`<svg class="dag" width="${M.W}" height="${M.H}" viewBox="0 0 ${M.W} ${M.H}" role="img" aria-label="オブジェクトと、その指し合う関係のグラフ">`;
  M.heads.forEach((t,k)=>{svg+=`<text class="chd" x="${M.XS[k]}" y="22">${esc(t)}</text>`;});
  svg+=`<text class="chd" x="${M.XS[0]-14}" y="22" text-anchor="end"><title>列は表示のための並べ方です。コミットはどのブランチにも属しません</title>親子のつながり</text>`;
  M.E.forEach((ed,i)=>{svg+=`<path class="ed${ed.k==='p'?' pa':''}" data-i="${i}" data-k="${ed.f}|${ed.t}|${ed.k}" d="${edgePath(ed,M)}"/>`;});
  svg+='<defs><marker id="rarrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path class="mk" d="M0 0L10 5L0 10z"/></marker></defs>';
  Object.entries(M.labels).forEach(([h,ls])=>{const p=M.pos[h];if(!p)return;
    const items=fitLabels(ls),y=p.y+2,cy=y+10;let x=GLBW-6;
    svg+=`<path class="rl" data-row="${h}" d="M${x} ${cy}L${(p.lx!=null?p.lx-7:M.XS[0]-4)} ${cy}" marker-end="url(#rarrow)"/>`;
    for(let i=items.length-1;i>=0;i--){const l=items[i],w=pillW(l.t);x-=w;
      const tip=l.more?l.more.map(z=>z.t).join('\n'):(l.ref||'');
      svg+=`<g class="lbl ${l.c}" data-ref="${esc(l.ref||'')}" data-row="${h}" transform="translate(${x},${y})"><title>${esc(tip)}</title><rect width="${w}" height="20" rx="10"/><text x="${w/2}" y="14" text-anchor="middle">${esc(l.t)}</text></g>`;
      const prev=items[i-1];
      if(prev&&prev.head&&l.cur){svg+=`<path class="rl hd" data-row="${h}" d="M${x-GAP_HEAD+2} ${cy}L${x-3} ${cy}" marker-end="url(#rarrow)"/>`;x-=GAP_HEAD;}else x-=6;}});
  M.all.forEach(h=>{const p=M.pos[h];let cl='nd';
    if(newset.has(h))cl+=' n-new';
    if(!M.reach.has(h))cl+=M.idxv.has(h)?' n-ix':M.relog.has(h)?' n-rl':' n-ur';
    const dot=p.lx!=null?`<line class="tick" x1="${p.lx-p.x+5}" y1="${NH/2}" x2="0" y2="${NH/2}"/><circle class="dot" cx="${p.lx-p.x}" cy="${NH/2}" r="5"/>`:'';
    svg+=`<g class="${cl}" data-h="${h}" transform="translate(${p.x},${p.y})">${dot}<rect width="${p.w}" height="${NH}" rx="4"/><text class="h" x="8" y="16">${s7(h)}</text><text class="nm" x="68" y="16">${esc(nodeName(h,M))}</text></g>`;});
  svg+='</svg>';
  const old=$('dag').querySelector('.dagwrap'),sc=old?[old.scrollLeft,old.scrollTop]:null;
  $('dag').innerHTML=M.all.length?`<div class="dagwrap">${svg}</div>`:'<p class="empty">表示するオブジェクトがありません（まだコミットがない、またはフィルタで隠れています）</p>';
  const wrap=$('dag').querySelector('.dagwrap');
  if(!wrap){$('info').textContent='';return;}
  const svgEl=wrap.querySelector('svg');
  // 拡大率
  const k=opt.fit?Math.max(0.4,Math.min(1,(wrap.clientWidth-4)/M.W)):opt.zoom;
  svgEl.style.width=Math.round(M.W*k)+'px';svgEl.style.height=Math.round(M.H*k)+'px';
  $('zv').textContent=(opt.fit?'自動 ':'')+Math.round(k*100)+'%';if(opt.fit)$('zoom').value=Math.round(k*100);
  // スクロール位置を保ち、新しいノードが見えていなければそこまで動かす
  if(sc){wrap.scrollLeft=sc[0];wrap.scrollTop=sc[1];}
  const ys=[...newset].filter(h=>M.pos[h]).map(h=>M.pos[h].y*k);
  if(ys.length){const y0=Math.min(...ys),y1=Math.max(...ys)+NH*k;if(y0<wrap.scrollTop||y1>wrap.scrollTop+wrap.clientHeight)wrap.scrollTop=Math.max(0,y1-wrap.clientHeight+40);}
  const nodes={};svgEl.querySelectorAll('.nd').forEach(g=>nodes[g.dataset.h]=g);
  const edges=[...svgEl.querySelectorAll('.ed')];
  const describe=h=>{const o=O[h];
    let s=`<b class="m">${s7(h)}</b>（${o.t}）`;
    if(o.t==='commit'){s+=`「${esc(o.s)}」。親は ${(o.p||[]).map(s7).join(' と ')||'なし'}。`;
      const rr=reachRefs(h,e);s+=rr.length?` 辿れる参照：${rr.map(esc).join('、')}。`:' どの参照からも辿れません。';}
    else if(o.t==='tag')s+=`${esc(o.n)} → ${s7(o.o)}。`;
    else{const by=namesOf(h,M.commits),ks=Object.keys(by);
      if(ks.length>1)s+=` 名前は親の tree に書かれるので、同じオブジェクトが ${ks.map(p=>`<b>${esc(p)}</b>（${by[p].map(s7).join(', ')}）`).join(' と ')} として使われています。`;
      else if(ks.length)s+=` ${esc(ks[0])}。`;
      const n=M.E.filter(x=>x.t===h&&x.k!=='p').length;
      s+=n?` tree ${n}個から指されています${n>1?'（共有）':''}。`:' どの tree からも指されていません。';}
    if(newset.has(h))s+=' この変化で新しく作られました。';
    if(!M.reach.has(h))s+=M.idxv.has(h)?' 今はインデックスだけが指しています。':M.relog.has(h)?' ブランチ等からは辿れず、reflog だけが覚えています。':' どこからも辿れません（gc で消える対象）。';
    return s+' クリックで中身（実体）を表示。';};
  const leaveSnap=()=>{S.snap=null;S.selC=headCommit(e.refs);S.pick=null;apply(null);};
  function apply(hov){
    const R=S.selC?closure(S.selC):new Set();
    svgEl.classList.toggle('snapmode',!!S.snap);
    Object.entries(nodes).forEach(([h,g])=>{const t=O[h].t;
      if(S.snap){g.classList.remove('dim');g.classList.toggle('in-snap',R.has(h));g.classList.toggle('off',!R.has(h));}
      else{g.classList.remove('in-snap','off');g.classList.toggle('dim',!!S.selC&&!R.has(h)&&!newset.has(h)&&t!=='commit'&&t!=='tag');}
      g.classList.toggle('n-sel',h===S.selC);g.classList.toggle('hov',h===hov);g.classList.toggle('pick',h===S.pick);
      const tn=g.querySelector('.nm'),nn=nodeName(h,M);if(tn.textContent!==nn)tn.textContent=nn;});
    edges.forEach(el=>{const x=M.E[+el.dataset.i];let c='ed'+(x.k==='p'?' pa':'');
      if(hov){if(x.t===hov)c+=' in';else if(x.f===hov)c+=' out';}
      else if(S.selC&&((x.k!=='p'&&R.has(x.f)&&R.has(x.t))||(!S.snap&&x.k==='p'&&x.f===S.selC)))c+=' on';
      if(!opt.alledges&&!/ (on|in|out)/.test(c)&&!(x.k==='p'&&!S.snap))c+=' hid';
      el.setAttribute('class',c);});
    const cnt={};R.forEach(h=>{cnt[O[h].t]=(cnt[O[h].t]||0)+1;});
    if(hov)$('info').innerHTML=describe(hov);
    else if(S.snap){$('info').innerHTML=`コミット <b class="m">${s7(S.snap)}</b>「${esc(O[S.snap].s)}」時点のスナップショットだけを塗っています（commit 1・tree ${cnt.tree||0}・blob ${cnt.blob||0}）。薄いノードは、このコミットからは辿れないもの。<button type="button" class="back" id="back">変化の表示に戻る</button>`;$('back').onclick=leaveSnap;}
    else if(S.selC)$('info').innerHTML=(M.cut?`<b>古いコミット ${M.cut}個を省略中</b>（表示コミット数で変更）。`:'')+`朱色＝この変化で増えたもの。太線＝今いるコミット <b class="m">${s7(S.selC)}</b>「${esc(O[S.selC].s)}」のスナップショット（tree ${cnt.tree||0}・blob ${cnt.blob||0}）。<b>コミットをクリックすると、そのコミット時点のノードだけを塗ります。</b>ほかのノードはクリックで中身を表示。`;
    else $('info').textContent='';}
  const litRef=(ref,row)=>{svgEl.querySelectorAll('.lit').forEach(x=>x.classList.remove('lit'));if(!ref&&!row)return;
    const set=new Set([ref]);const hb=(e.refs.HEAD||'').startsWith('ref: ')?e.refs.HEAD.slice(5):null;if(ref==='HEAD'&&hb)set.add(hb);
    svgEl.querySelectorAll(`[data-row="${row}"]`).forEach(x=>{if(x.classList.contains('lbl')?set.has(x.dataset.ref):(x.classList.contains('hd')?set.has('HEAD'):true))x.classList.add('lit');});};
  svgEl.addEventListener('mouseover',ev=>{const lb=ev.target.closest('.lbl');
    if(lb){apply(lb.dataset.row);litRef(lb.dataset.ref,lb.dataset.row);const r=lb.dataset.ref;
      $('info').innerHTML=r?describeRef(r,e):'ここにまとめた参照：'+esc(lb.querySelector('title').textContent.split('\n').join('、'));return;}
    litRef(null,null);const g=ev.target.closest('.nd');if(g)apply(g.dataset.h);});
  svgEl.addEventListener('mouseleave',()=>apply(null));
  svgEl.addEventListener('click',ev=>{const lb=ev.target.closest('.lbl');if(lb){if(lb.dataset.ref)showRefDetail(lb.dataset.ref,e);return;}
    const g=ev.target.closest('.nd');
    if(!g){if(S.snap)leaveSnap();return;}
    const h=g.dataset.h,o=O[h];
    if(o.t==='commit'){S.selC=h;S.snap=h;}else if(o.t==='tag'&&O[o.o]){S.selC=o.o;S.snap=o.o;}
    S.pick=h;apply(null);showDetail(h);});
  render.leave=()=>{if(S.snap)leaveSnap();};
  apply(null);
  animateDag(svgEl,M,prevSnap,staged);
}

// ================================================================ 遷移のアニメーション
// 画面を作り直す前の図（ノード・線・札の位置）を覚えておき、作り直した後に差分だけを動かす。
// 順番は Git が実際に書く順：tree・blob → commit（親への線が伸びてつながり、ノードが現れる）→ 参照（札が移る）
const RM=window.matchMedia?matchMedia('(prefers-reduced-motion: reduce)'):{matches:false};
const TR=/translate\(([-\d.]+),([-\d.]+)\)/;
function snapshotDag(svgEl){
  if(!svgEl)return null;const nodes=new Set(),edges=new Map(),labels=new Map(),rls=new Set(),lhtml=new Map();
  svgEl.querySelectorAll('.nd').forEach(g=>nodes.add(g.dataset.h));
  svgEl.querySelectorAll('.ed').forEach(p=>edges.set(p.dataset.k,p.getAttribute('d')));
  svgEl.querySelectorAll('.lbl').forEach(g=>{const m=TR.exec(g.getAttribute('transform')||'');if(g.dataset.ref&&m){labels.set(g.dataset.ref,[+m[1],+m[2]]);lhtml.set(g.dataset.ref,g.outerHTML);}});
  svgEl.querySelectorAll('.rl').forEach(p=>rls.add(p.getAttribute('d')));
  return {nodes,edges,labels,rls,lhtml};}
function animateDag(svgEl,M,prev,staged){
  if(!prev||!opt.anim||RM.matches||!svgEl||!svgEl.animate)return;
  const ease='cubic-bezier(.3,.7,.2,1)',D=420,GAP=80;
  // 1) 同じ線の形が変わったときは、形を変えながら移る（「列を見やすく」の切り替えなど）
  let n=0;svgEl.querySelectorAll('.ed').forEach(p=>{const o=prev.edges.get(p.dataset.k),d=p.getAttribute('d');
    if(o&&o!==d&&n++<400)try{p.animate([{d:`path("${o}")`},{d:`path("${d}")`}],{duration:500,easing:ease});}catch(_){}});
  if(!staged)return;
  const newN=[...svgEl.querySelectorAll('.nd')].filter(g=>!prev.nodes.has(g.dataset.h));
  const newE=[...svgEl.querySelectorAll('.ed')].filter(p=>!prev.edges.has(p.dataset.k));
  if(newN.length>250||newE.length>500)return;           // 一度に増えすぎたときは動かさない
  const fade=(el,at,dur=D)=>el.animate([{opacity:0,offset:0}],{duration:dur,delay:at,easing:ease,fill:'backwards'});
  const pop=(g,at)=>{fade(g,at);const c=g.querySelector('.dot');
    if(c)try{c.animate([{r:'0px',offset:0}],{duration:D,delay:at,easing:'cubic-bezier(.3,1.6,.5,1)',fill:'backwards'});}catch(_){}};
  const done=new Set();
  const draw=(p,at,fromEnd)=>{done.add(p);if(p.classList.contains('hid'))return;let L=0;try{L=p.getTotalLength();}catch(_){}
    if(!L){fade(p,at);return;}
    p.style.strokeDasharray=L+' '+L;
    const a=p.animate([{strokeDashoffset:(fromEnd?-L:L)+'px'},{strokeDashoffset:'0px'}],{duration:D,delay:at,easing:ease,fill:'backwards'});
    a.onfinish=a.oncancel=()=>{p.style.strokeDasharray='';};};
  const typ=g=>O[g.dataset.h].t,kind=p=>p.dataset.k.slice(-1),from=p=>p.dataset.k.split('|')[0];
  let t=0;
  // 2) tree と blob（コミットより先に書かれる）
  const tb=newN.filter(g=>typ(g)==='tree'||typ(g)==='blob'),te=newE.filter(p=>kind(p)==='t');
  if(tb.length||te.length){tb.forEach(g=>pop(g,t));te.forEach(p=>draw(p,t,false));t+=D+GAP;}
  // 3) commit と tag：古い順に。親への線を親の側から伸ばし、つながったところでノードが現れる
  const cs=newN.filter(g=>typ(g)==='commit'||typ(g)==='tag').sort((a,b)=>M.pos[a.dataset.h].y-M.pos[b.dataset.h].y);
  const step=cs.length>6?160:D+GAP;
  cs.forEach((g,i)=>{const h=g.dataset.h,at=t+i*step,pe=newE.filter(p=>from(p)===h&&kind(p)==='p');
    pe.forEach(p=>draw(p,at,true));const ap=at+(pe.length?D*0.75:0);pop(g,ap);
    newE.filter(p=>from(p)===h&&kind(p)==='c').forEach(p=>draw(p,ap,false));});
  if(cs.length)t+=(cs.length-1)*step+D*0.75+D*0.6;
  newE.filter(p=>!done.has(p)).forEach(p=>draw(p,0,false));
  newN.filter(g=>!tb.includes(g)&&!cs.includes(g)).forEach(g=>pop(g,0));
  // 4) 参照：ブランチ・HEAD などの札が、元の位置から新しい位置へ移る（新しい札は現れる）
  svgEl.querySelectorAll('.lbl').forEach(g=>{const r=g.dataset.ref,m=TR.exec(g.getAttribute('transform')||'');if(!r||!m)return;
    const nx=+m[1],ny=+m[2],o=prev.labels.get(r);
    if(o&&(o[0]!==nx||o[1]!==ny))g.animate([{transform:`translate(${o[0]}px,${o[1]}px)`},{transform:`translate(${nx}px,${ny}px)`}],{duration:D+160,delay:t,easing:ease,fill:'backwards'});
    else if(!o)fade(g,t+D*0.4);});
  svgEl.querySelectorAll('.rl').forEach(p=>{if(!prev.rls.has(p.getAttribute('d')))fade(p,t+D*0.5);});
  // 消えた参照（ブランチの削除など）：元の位置に札の写しを置き、薄くして消す
  const now=new Set([...svgEl.querySelectorAll('.lbl')].map(g=>g.dataset.ref));
  prev.lhtml.forEach((html,r)=>{if(now.has(r))return;const w=document.createElementNS('http://www.w3.org/2000/svg','g');w.innerHTML=html;
    const g=w.firstElementChild;if(!g)return;g.classList.add('ghost');g.style.pointerEvents='none';svgEl.appendChild(g);
    const a=g.animate([{opacity:1},{opacity:0,transform:(g.getAttribute('transform')||'').replace(/translate\(([-\d.]+),([-\d.]+)\)/,(_,x,y)=>`translate(${x}px,${+y-8}px)`)}],{duration:D+200,delay:t,easing:ease,fill:'forwards'});
    a.onfinish=a.oncancel=()=>g.remove();});
}

// ================================================================ 要約（この変化で何が変わったか）
// ================================================================ 見出しの日本語化
// reflog の記録（.git/logs/ に書かれる英語の1行）を、何をした操作かが分かる日本語にする。元の記録は要約欄に残す
const HEX40=/^[0-9a-f]{40}$/,sh=x=>HEX40.test(x)||/^[0-9a-f]{7,39}$/.test(x)?'コミット '+x.slice(0,7)+' ':x,rn=x=>x.replace(/^remotes\//,'');
const JA_RULES=[
  [/^clone: from (.+)$/,m=>`${m[1]} から clone（全オブジェクトを受け取り、main を作成）`],
  [/^commit \(initial\): (.*)$/,m=>`最初のコミット「${m[1]}」`],
  [/^commit \(amend\): (.*)$/,m=>`コミットを作り直し（--amend）「${m[1]}」`],
  [/^commit \(merge\): (.*)$/,m=>`マージのコミットを作成「${m[1]}」（コンフリクトを解決して commit）`],
  [/^commit: (.*)$/,m=>`コミット「${m[1]}」`],
  [/^checkout: moving from (\S+) to (\S+)$/,m=>HEX40.test(m[2])?(HEX40.test(m[1])?`HEAD を${sh(m[1])}から${sh(m[2])}に移した（detached HEAD のまま）`:`HEAD を${sh(m[2])}に直接向けた（detached HEAD）`)
     :HEX40.test(m[1])?`HEAD を${sh(m[1])}から ${m[2]} に戻した`:`HEAD が指すブランチを ${m[1]} から ${m[2]} に切り替え`],
  [/^branch: Created from HEAD$/,()=>'今のコミットを指すブランチを作成'],
  [/^branch: Created from (.+)$/,m=>`${sh(m[1]).trim()} を指すブランチを作成`],
  [/^Branch: renamed (\S+) to (\S+)$/,m=>`ブランチ名を ${m[1].replace(/^refs\/heads\//,'')} から ${m[2].replace(/^refs\/heads\//,'')} に変更`],
  [/^merge (\S+): Fast-forward$/,m=>`${rn(m[1])} を早送りでマージ（ブランチが指すコミットを変えるだけ）`],
  [/^merge (\S+): Merge made by .*$/,m=>`${rn(m[1])} をマージ（親を2つ持つコミットを作成）`],
  [/^pull(?: [^:]+)?: Fast-forward$/,()=>'pull（fetch してから早送りでマージ）'],
  [/^pull(?: [^:]+)?: Merge made by .*$/,()=>'pull（fetch してから、親を2つ持つマージのコミットを作成）'],
  [/^pull(?: [^:]+)?: (.+)$/,m=>`pull（fetch してから取り込み）：${m[1]}`],
  [/^(remotes\/\S+): update by push$/,m=>`push の後、${rn(m[1])} を相手の新しい位置に更新`],
  [/^(remotes\/\S+): (?:fetch|pull)(?: [^:]+)?: fast-forward$/,m=>`fetch で ${rn(m[1])} を更新（早送り）`],
  [/^(remotes\/\S+): (?:fetch|pull)(?: [^:]+)?: forced-update$/,m=>`fetch で ${rn(m[1])} を更新（強制。相手の履歴が書き換わっていた）`],
  [/^(remotes\/\S+): (?:fetch|pull)(?: [^:]+)?: storing head$/,m=>`fetch で ${rn(m[1])} を作成`],
  [/^cherry-pick: (.*)$/,m=>`cherry-pick「${m[1]}」（変更だけを今のブランチの先に作り直す）`],
  [/^revert: Revert "(.*)"$/,m=>`revert：「${m[1]}」を打ち消すコミットを追加`],
  [/^revert: (.*)$/,m=>`revert：「${m[1]}」（打ち消すコミットを追加）`],
  [/^reset: moving to HEAD(（.*）)?$/,()=>'reset（ブランチが指すコミットは今のまま、インデックスなどを戻す。git stash も内部でこれを行う）'],
  [/^reset: moving to (\S+?)(（.*）)?$/,m=>`reset で、ブランチが指すコミットを ${sh(m[1]).trim()} に戻す${m[2]||''}`],
  [/^stash: (.*)$/,m=>`stash で作業中の変更を退避（${m[1]}）`],
  [/^rebase(?: -i)? \(start\): checkout (\S+)$/,m=>`rebase を開始（${sh(m[1])} の上で作り直す）`],
  [/^rebase(?: -i)? \(finish\): returning to refs\/heads\/(\S+)$/,m=>`rebase の完了（${m[1]} に戻る）`],
  [/^rebase(?: -i)? \((\w+)\): (.*)$/,m=>`rebase の途中（${m[1]}）：${m[2]}`],
];
// 2つの記録で1つの操作になるもの（switch -c、stash など）は、まとめて1つの文にする
const JA_COMBOS=[
  [segs=>{const c=segs.findIndex(x=>/^checkout: moving from \S+ to (?![0-9a-f]{40}$)\S+$/.test(x)),b=segs.findIndex(x=>/^branch: Created from /.test(x));return c>=0&&b>=0?[c,b]:null;},
   (segs,[c,b])=>{const to=segs[c].match(/ to (\S+)$/)[1],fr=segs[b].replace(/^branch: Created from /,'');return `${fr==='HEAD'?'今のコミット':sh(fr).trim()+' '}を指すブランチ ${to} を作り、HEAD をそこに切り替え（git switch -c）`;}],
  [segs=>{const t=segs.findIndex(x=>/^stash: /.test(x)),r=segs.findIndex(x=>/^reset: moving to HEAD/.test(x));return t>=0&&r>=0?[t,r]:null;},
   (segs,[t])=>`stash で作業中の変更を退避（${segs[t].replace(/^stash: /,'')}）。内部で reset して、インデックスとワークツリーを HEAD に戻した`],
  [segs=>{const m=segs.indexOf('MERGE_HEAD を作成');return m>=0?[m,segs.indexOf('ORIG_HEAD を書き換え')].filter(i=>i>=0):null;},
   ()=>'merge がコンフリクトで途中で止まった（MERGE_HEAD を作成、ORIG_HEAD を書き換え）'],
  [segs=>{const m=segs.indexOf('refs/bisect/bad を書き換え');return m>=0?[m]:null;},()=>'bisect で「悪い」と判定（refs/bisect/bad を書き換え）'],
];
function jaLabel(label){
  let segs=String(label).split(' / ');
  for(const [find,make] of JA_COMBOS){const ix=find(segs);if(ix){const text=make(segs,ix),first=Math.min(...ix);segs=segs.map((x,i)=>i===first?{done:text}:ix.includes(i)?null:x).filter(x=>x!==null);}}
  return segs.map(seg=>{if(seg&&seg.done)return seg.done;for(const [re,f] of JA_RULES){const m=seg.match(re);if(m)return f(m);}return seg;}).join(' / ');}
function renderSum(e){
  const d=e.diff,ord={commit:0,tree:1,blob:2,tag:3},head=headCommit(e.refs);
  const commits=e.shown.filter(h=>O[h]&&O[h].t==='commit');
  const nameOf=h=>{const o=O[h]||{};if(o.t==='commit')return o.s;if(o.t==='tag')return o.n;
    const p=(head&&pathsIn(head)[h])||Object.keys(namesOf(h,commits))[0];if(p)return p;
    for(const [q,x] of Object.entries(e.index||{}))if(x===h)return q;return '';};
  const nl=d.new.slice().sort((a,b)=>ord[(O[a]||{}).t]-ord[(O[b]||{}).t]).map(h=>{const t=(O[h]||{t:'?'}).t;
    return `<li><span class="ty ${t}">${t}</span><span class="hx">${s7(h)}</span> ${esc(nameOf(h))}</li>`;}).join('')||'<li class="none">0個</li>';
  const gl=d.gone.length?`<li class="none">削除：${d.gone.length}個（${d.gone.slice(0,6).map(s7).join(', ')}${d.gone.length>6?' …':''}）</li>`:'';
  const rl=d.refs.map(r=>`<li><code>.git/${esc(r.name)}</code><br>${refVal(r.old)} → <b>${refVal(r.new)}</b></li>`).join('')||'<li class="none">変化なし</li>';
  const il=d.index.map(x=>`<li>index <code>${esc(x.path)}</code>：${x.old?s7(x.old):'（なし）'} → <b>${x.new?s7(x.new):'（削除）'}</b></li>`).join('');
  const sl=(e.status||[]).slice(0,12).map(s=>`<li>worktree <code>${esc(s)}</code></li>`).join('');
  const lg=(e.logs||[]).map(l=>`<li class="none">logs/${esc(l.ref)}：${esc(l.msg)}</li>`).join('');
  $('sum').innerHTML=`<h2 title="${esc(jaLabel(e.label))}">#${e.id} ${esc(jaLabel(e.label))}</h2>${jaLabel(e.label)!==e.label?`<p class="raw">reflog の記録：<code>${esc(e.label)}</code></p>`:''}
<div class="meta">${esc(e.time)} ・ オブジェクト ${e.total}個（commit ${e.commits}）${e.past?' ・ <b>reflog から再構成した過去の状態</b>（インデックスとワークツリーは記録がないため表示しません）':` ・ 個別ファイル ${e.loose}個 ・ pack ${e.packs.length}個`}${e.truncated?' ・ <b>サーバー側で一部だけ送信中（--max-commits）</b>':''}${e.rebase?' ・ <b>rebase の途中</b>':''}</div>
<div class="cols"><div><h3>増えたオブジェクト</h3><ul>${nl}${gl}</ul></div><div><h3>書き換わった参照（ファイル）</h3><ul>${rl}</ul></div><div><h3>インデックス・ワークツリー・reflog</h3><ul>${il}${sl}${lg}${!il&&!sl&&!lg?(e.past?'<li class="none">（過去の再構成のため記録なし）</li>':'<li class="none">変化なし（ワークツリーもきれい）</li>'):''}</ul></div></div>`;
}

// ================================================================ オブジェクトの実体（ノードをクリックしたとき）
async function getDetail(h){
  if(SAMPLE)return (S.cur>=SAMPLE.gc?SAMPLE.after:SAMPLE.before)[h]||{error:'記録がありません'};
  const r=await fetch('/api/object?h='+encodeURIComponent(h));return r.json();}
async function showDetail(h){
  const d=$('detail');d.hidden=false;d.textContent='読み込み中…';
  try{const j=await getDetail(h);
    if(j.error){d.textContent=j.error;return;}
    let rr='';const ce=entry();
    if(j.t==='commit'&&ce&&O[h]){const l=reachRefs(h,ce);
      rr=`<dt>辿れる参照</dt><dd>${l.length?l.map(x=>`<b>${esc(x)}</b>`).join('、'):'なし（どの参照からも辿れない）'}<br><small>コミットはどのブランチにも属しません。ブランチは先端の1個を指すだけで、ここに挙げたのは、指している先から親を辿るとこのコミットに着く参照です。グラフの列（縦線）は、見やすくするための並べ方で、Git のデータにはありません。</small></dd>`;}
    d.innerHTML=`<button type="button" class="btn x" id="dx">閉じる</button><h3><span class="ty ${esc(j.t)}">${esc(j.t)}</span><span class="m">${esc(j.h)}</span></h3>
<dl><dt>実体の場所</dt><dd><code>${esc(j.where)}</code></dd><dt>展開した先頭</dt><dd><code>${esc(j.header)}</code>（種類・サイズ・NUL。この後に下の中身が続く）</dd><dt>サイズ</dt><dd>${j.size} バイト</dd>${rr}</dl>
<pre>${esc(j.body)}</pre>`;
    $('dx').onclick=()=>{d.hidden=true;S.pick=null;};
  }catch(err){d.textContent='取得できませんでした: '+err;}}

function showRefDetail(n,e){
  const d=$('detail');d.hidden=false;const ch=refChain(n,e);if(!ch.length){d.textContent='その参照はありません';return;}
  const v=e.refs[n],loc=refLoc(n,e),packed=e.refloc&&e.refloc[n]==='packed';
  const body=packed?`${v} ${n}`:`${v}`;
  const chain=ch.map(x=>`<code>${esc(x.name)}</code>`).join(' → ');
  const last=ch[ch.length-1].value,o=O[last];
  let end='';if(o&&o.t==='tag')end=` → tag オブジェクト <code>${s7(last)}</code> → commit <code>${s7(o.o)}</code>「${esc((O[o.o]||{}).s||'')}」`;else if(o)end=` → ${o.t} <code>${s7(last)}</code>${o.t==='commit'?'「'+esc(o.s)+'」':''}`;
  d.innerHTML=`<button type="button" class="btn x" id="dx">閉じる</button><h3><span class="ty tag" style="border-style:solid">参照</span><span class="m">${esc(n)}</span></h3>
<dl><dt>実体の場所</dt><dd><code>${esc(loc)}</code></dd><dt>辿ると</dt><dd>${chain}${end}</dd><dt>意味</dt><dd>${refMeaning(n,e)}</dd></dl>
<pre>${esc(body)}${packed?'\n（packed-refs の中の、この参照の行）':'\n（ファイルの中身。これだけのテキストファイル）'}</pre>`;
  $('dx').onclick=()=>{d.hidden=true;};}

// ================================================================ 履歴
function renderTL(){
  $('tl').innerHTML=H.slice().reverse().map(e=>{const d=e.diff;let c='';
    if(d.new.length)c+=`<span class="chip n">+${d.new.length} オブジェクト</span>`;
    if(d.refs.length)c+=`<span class="chip">参照 ${d.refs.length}</span>`;
    if(d.index.length)c+=`<span class="chip">index ${d.index.length}</span>`;
    if(d.gone.length)c+=`<span class="chip">−${d.gone.length}</span>`;
    if(e.past)c+='<span class="chip" title="reflog から再構成">過去</span>';
    const ls=LESSON(e.id),lt=ls?`<span class="lt">${ls.no!=null?ls.no+'. ':''}${esc(ls.title)}</span>`:'';
    return `<li><button type="button" data-id="${e.id}" class="${e.id===S.cur?'sel':''}"><span class="tm">#${e.id} ${esc(e.time)}</span>${lt}<span class="lb" title="${esc(e.label)}">${esc(jaLabel(e.label))}</span>${c}</button></li>`;}).join('');}
// ================================================================ 説明つき再生（埋め込みデータに lessons があるとき）
const LESSON=id=>SAMPLE&&SAMPLE.lessons?SAMPLE.lessons[id]:null;
const LESSON_IDS=()=>H.map(x=>x.id).filter(id=>LESSON(id));
function stepLesson(d){const ids=LESSON_IDS();if(!ids.length)return;let i=ids.indexOf(S.cur);
  if(i<0){i=d>0?ids.findIndex(x=>x>S.cur):ids.length-1-[...ids].reverse().findIndex(x=>x<S.cur);if(i<0||i>=ids.length)return;}else i+=d;
  if(i<0||i>=ids.length)return;$('follow').checked=false;select(ids[i]);
  const b=$('tl').querySelector('button.sel');if(b)revealInList(b);}
// 選んだ行が見えるように、履歴の欄の中だけをスクロールする（ページ全体は動かさない）
function revealInList(b){let sc=b.parentElement;while(sc&&sc!==document.body){const o=getComputedStyle(sc).overflowY;if((o==='auto'||o==='scroll')&&sc.scrollHeight>sc.clientHeight)break;sc=sc.parentElement;}
  if(!sc||sc===document.body)return;const r=b.getBoundingClientRect(),c=sc.getBoundingClientRect();
  if(r.top<c.top)sc.scrollTop-=c.top-r.top+8;else if(r.bottom>c.bottom)sc.scrollTop+=r.bottom-c.bottom+8;}
function renderLesson(e){const el=$('lesson'),ls=LESSON(e.id);if(!el)return;
  if(!ls){el.hidden=!(SAMPLE&&SAMPLE.lessons);if(!el.hidden)el.innerHTML=`<div class="lh"><h2 style="color:var(--mut);font-size:15px">（この変化には説明がありません。前後のステップの途中の状態です）</h2><div class="nav"><button type="button" class="btn" data-go="-1">← 前へ</button><button type="button" class="btn" data-go="1">次へ →</button></div></div>`;return;}
  const ids=LESSON_IDS(),i=ids.indexOf(e.id);el.hidden=false;
  el.innerHTML=`<div class="lh"><span class="no">${ls.no!=null?ls.no:''}/${ids.length-1}</span><h2>${esc(ls.title)}</h2><div class="nav"><button type="button" class="btn" data-go="-1" ${i<=0?'disabled':''}>← 前へ</button><button type="button" class="btn" data-go="1" ${i>=ids.length-1?'disabled':''}>次へ →</button></div></div>
<div class="body">${ls.proc?`<p class="proc"><b>処理</b>${ls.proc}</p>`:''}${ls.cmd?`<pre>${esc(ls.cmd)}</pre>`:''}${ls.html||''}</div>`;}
document.addEventListener('click',ev=>{const b=ev.target.closest('#lesson [data-go]');if(b)stepLesson(+b.dataset.go);});
document.addEventListener('keydown',ev=>{if(!(SAMPLE&&SAMPLE.lessons)||ev.altKey||ev.ctrlKey||ev.metaKey)return;if(/INPUT|SELECT|TEXTAREA/.test((ev.target.tagName||'')))return;
  if(ev.key==='ArrowRight'){ev.preventDefault();stepLesson(1);}else if(ev.key==='ArrowLeft'){ev.preventDefault();stepLesson(-1);}});
function select(id){const e=H.find(x=>x.id===id);if(!e)return;
  S.cur=id;S.selC=null;S.snap=null;S.pick=null;$('detail').hidden=true;renderTL();renderLesson(e);renderSum(e);render(e);}
const rerender=()=>{const e=entry();if(e)render(e);};
let rzT=null;const rerenderSoon=()=>{clearTimeout(rzT);rzT=setTimeout(rerender,120);};
$('tl').addEventListener('click',ev=>{const b=ev.target.closest('button');if(!b)return;$('follow').checked=false;select(+b.dataset.id);});

// ================================================================ 操作部品（表示の切り替え・サイズ・拡大率・テーマ）
$('anim').addEventListener('change',ev=>{opt.anim=ev.target.checked;saveLayout();});
// 設定メニュー（ハンバーガー）
const menuOpen=v=>{$('menu').hidden=!v;$('menubtn').setAttribute('aria-expanded',v?'true':'false');};
$('menubtn').addEventListener('click',ev=>{ev.stopPropagation();menuOpen($('menu').hidden);});
document.addEventListener('click',ev=>{if(!$('menu').hidden&&!ev.target.closest('.menuw'))menuOpen(false);});
document.addEventListener('keydown',ev=>{if(ev.key==='Escape'&&!$('menu').hidden){menuOpen(false);$('menubtn').focus();ev.stopImmediatePropagation();}},true);
['blobs','unreach','alledges','tidy'].forEach(k=>$(k).addEventListener('change',ev=>{opt[k]=ev.target.checked;rerender();saveLayout();}));
$('follow').addEventListener('change',ev=>{if(ev.target.checked&&H.length)select(H[H.length-1].id);});
const root=document.documentElement,LS='gitviz-layout-v2';
const saveLayout=()=>store.set(LS,JSON.stringify({aw:root.style.getPropertyValue('--gv-aw'),sh:root.style.getPropertyValue('--gv-sh'),dh:root.style.getPropertyValue('--gv-dh'),fit:opt.fit,zoom:opt.zoom,alledges:opt.alledges,tidy:opt.tidy,anim:opt.anim,maxc:opt.maxc}));
function splitter(id,prop,axis,current,min,max,after){
  const el=$(id);let start=0,base=0;
  const set=v=>{root.style.setProperty(prop,Math.round(Math.max(min(),Math.min(max(),v)))+'px');if(after)after();};
  el.addEventListener('pointerdown',ev=>{ev.preventDefault();el.setPointerCapture(ev.pointerId);el.classList.add('drag');start=axis==='x'?ev.clientX:ev.clientY;base=current();});
  el.addEventListener('pointermove',ev=>{if(el.classList.contains('drag'))set(base+((axis==='x'?ev.clientX:ev.clientY)-start));});
  const end=()=>{if(!el.classList.contains('drag'))return;el.classList.remove('drag');saveLayout();};
  el.addEventListener('pointerup',end);el.addEventListener('pointercancel',end);
  el.addEventListener('keydown',ev=>{const d={ArrowLeft:-20,ArrowUp:-20,ArrowRight:20,ArrowDown:20}[ev.key];if(d==null)return;ev.preventDefault();set(current()+d);saveLayout();});}
const asideEl=document.querySelector('aside');
splitter('sp-a','--gv-aw','x',()=>asideEl.getBoundingClientRect().width,()=>180,()=>Math.max(200,innerWidth*0.6),()=>{if(opt.fit)rerenderSoon();});
splitter('sp-s','--gv-sh','y',()=>$('sum').getBoundingClientRect().height,()=>90,()=>innerHeight*0.7);
splitter('sp-d','--gv-dh','y',()=>{const w=$('dag').querySelector('.dagwrap');return w?w.getBoundingClientRect().height:400;},()=>160,()=>innerHeight*2);
const setZoom=z=>{opt.fit=false;$('fit').checked=false;opt.zoom=Math.max(0.4,Math.min(1.5,Math.round(z*100)/100));$('zoom').value=Math.round(opt.zoom*100);rerender();saveLayout();};
$('zoom').addEventListener('input',ev=>setZoom(ev.target.value/100));
$('fit').addEventListener('change',ev=>{opt.fit=ev.target.checked;rerender();saveLayout();});
$('maxc').addEventListener('change',ev=>{opt.maxc=Math.max(5,Math.min(2000,+ev.target.value||60));ev.target.value=opt.maxc;rerender();saveLayout();});
$('dag').addEventListener('wheel',ev=>{if(!(ev.ctrlKey||ev.metaKey))return;ev.preventDefault();setZoom(+$('zoom').value/100+(ev.deltaY<0?0.05:-0.05));},{passive:false});
// ================================================================ 欄の折りたたみ（見出しをクリック。状態は保存）
const FOLD_KEY='gitviz-fold',FOLD=(()=>{try{return JSON.parse(store.get(FOLD_KEY)||'{}');}catch(_){return {};}})();
function foldable(key,label,targets,host){
  const els=targets.map(t=>typeof t==='string'?$(t)||document.querySelector(t):t).filter(Boolean);if(!els.length)return;
  const h=document.createElement('div');h.className='fh';h.dataset.fold=key;
  h.innerHTML=`<button type="button" class="fold" aria-expanded="true">${label}</button>`;
  (host||els[0]).before(h);const b=h.firstChild;
  const set=open=>{b.setAttribute('aria-expanded',open?'true':'false');els.forEach(el=>el.classList.toggle('folded',!open));
    const sm=b.querySelector('small');if(sm)sm.textContent=open?'':'（折りたたみ中）';};
  b.innerHTML=label+' <small></small>';set(FOLD[key]!==true);
  b.addEventListener('click',()=>{const open=b.getAttribute('aria-expanded')!=='true';FOLD[key]=!open;store.set(FOLD_KEY,JSON.stringify(FOLD));set(open);});}
foldable('sum','変化の要約',['sum','sp-s']);
foldable('legend','凡例',['.legend']);
foldable('info','選んでいるもの・カーソルの説明',['info']);
$('resetsz').addEventListener('click',()=>{['--gv-aw','--gv-sh','--gv-dh'].forEach(k=>root.style.removeProperty(k));opt.fit=true;opt.zoom=1;$('fit').checked=true;store.del(LS);rerender();});
try{const s=JSON.parse(store.get(LS)||'null');if(s){['aw','sh','dh'].forEach(k=>{if(s[k])root.style.setProperty('--gv-'+k,s[k]);});opt.fit=s.fit!==false;opt.zoom=s.zoom||1;opt.alledges=!!s.alledges;$('alledges').checked=opt.alledges;opt.tidy=s.tidy!==false;$('tidy').checked=opt.tidy;opt.anim=s.anim!==false;$('anim').checked=opt.anim;if(s.maxc){opt.maxc=s.maxc;$('maxc').value=s.maxc;}$('fit').checked=opt.fit;$('zoom').value=Math.round(opt.zoom*100);}}catch(_){}
function setTheme(v){if(v)root.setAttribute('data-theme',v);else root.removeAttribute('data-theme');$('theme').value=v||'';store.set('gitviz-theme',v||'');}
$('theme').addEventListener('change',ev=>setTheme(ev.target.value));
{const t=store.get('gitviz-theme');if(t)setTheme(t);}
addEventListener('resize',()=>{if(opt.fit)rerenderSoon();});
document.addEventListener('keydown',ev=>{if(ev.key==='Escape'&&render.leave)render.leave();});

// ================================================================ データの読み込み（サンプル または gitviz.py から）
function loadState(j){Object.assign(O,j.objs);H=j.history;$('repo').textContent=j.repo;
  const keep=H.some(x=>x.id===S.cur)&&!$('follow').checked;
  if(H.length)select(keep?S.cur:H[H.length-1].id);else renderTL();}
if(SAMPLE){
  $('conn').innerHTML='<span class="dot"></span>サンプル（記録した状態を再生）';
  $('note').hidden=false;$('note').innerHTML='<div id="note-body">'+(SAMPLE.note||'')+'</div>';foldable('note','案内',['note-body']);
  if(SAMPLE.lessons)foldable('lesson','このステップの説明',['lesson']);
  $('followL').style.display='none';$('follow').checked=false;
  loadState(SAMPLE.state);
  if(SAMPLE.lessons){const ids=LESSON_IDS();if(ids.length)select(ids[0]);}
}else{
  let lost=false;
  const connect=()=>{const es=new EventSource('/events');
    es.onopen=()=>{$('conn').innerHTML='<span class="dot"></span>監視中';
      if(lost){lost=false;fetch('/api/state').then(r=>r.json()).then(loadState);}};   // 切れていた間の変化を取り直す
    es.onerror=()=>{lost=true;$('conn').innerHTML='<span class="dot off"></span>再接続中…';};
    es.onmessage=ev=>{const m=JSON.parse(ev.data);Object.assign(O,m.objs);
      if(H.some(x=>x.id===m.entry.id))return;H.push(m.entry);if(H.length>5000)H.shift();
      if($('follow').checked)select(m.entry.id);else renderTL();};};
  fetch('/api/state').then(r=>r.json()).then(j=>{loadState(j);connect();})
    .catch(err=>{$('sum').innerHTML='<p class="empty">gitviz.py に接続できません: '+esc(err)+'</p>';});
}
}
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
