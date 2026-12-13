#!/usr/bin/env python3
"""src/server.py と src/page.html を組み立てて、1ファイルで動く gitviz.py を作る"""
import pathlib
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parent
server = (root / 'src' / 'server.py').read_text(encoding='utf-8')
page = (root / 'src' / 'page.html').read_text(encoding='utf-8')
if "'''" in page:
    sys.exit("エラー: page.html に ''' を含めないでください（埋め込みが壊れます）")
if server.count('@@PAGE@@') != 1:
    sys.exit('エラー: src/server.py に @@PAGE@@ がちょうど1つ必要です')
out = root / 'gitviz.py'
out.write_text(server.replace('@@PAGE@@', page), encoding='utf-8')
subprocess.run([sys.executable, '-m', 'py_compile', str(out)], check=True)
print(f'{out.name} を作りました（{out.stat().st_size:,} バイト）')
