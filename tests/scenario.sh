#!/usr/bin/env bash
# 一時的なリポジトリで一連の git 操作を行い、gitviz が検知した変化の見出しを表示する（目視確認用）
#   使い方: bash tests/scenario.sh
set -eu
HERE="$(cd "$(dirname "$0")/.." && pwd)"
PORT=${PORT:-8899}
T="$(mktemp -d)"
trap 'kill $PID 2>/dev/null || true; rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null
cd "$T" && git init -q -b main && git config user.name test && git config user.email test@example.com && git config gc.auto 0
echo '# demo' > README.md && mkdir src && echo 'print("hi")' > src/a.py && git add . && git commit -qm first
python3 "$HERE/gitviz.py" "$T" --no-open --port "$PORT" > "$T.log" 2>&1 & PID=$!
sleep 1.5
step(){ eval "$@" >/dev/null 2>&1; sleep 1.0; }
echo 'print("hello")' > src/a.py; sleep 0.6
step git add src/a.py
step git commit -qm second
step git switch -q -c feature
echo x > src/b.py; step "git add src/b.py && git commit -qm 'add b'"
step git switch -q main
echo more >> README.md; step git commit -qam readme
step git switch -q feature
step git rebase -q main
step git switch -q main
step "git merge -q --no-ff -m 'merge feature' feature"
step "git tag -a v1 -m release"
echo tmp >> README.md; step git stash -q
step git stash pop -q
step git checkout -q -- README.md
step git reset -q --hard HEAD~1
step git cherry-pick feature
step git branch -D feature
mkdir greeting && git mv src greeting/en >/dev/null && step "git commit -qm 'move src'"
step git gc -q
curl -s "localhost:$PORT/api/state" | python3 -c '
import json, sys
j = json.load(sys.stdin)
for e in j["history"]:
    d = e["diff"]
    lab = e["label"][:70]
    print("#%-3d %-72s +%d オブジェクト  参照 %d" % (e["id"], lab, len(d["new"]), len(d["refs"])))
'
