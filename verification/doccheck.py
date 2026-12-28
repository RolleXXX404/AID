"""Check executable snippets, the displayed assembly and the offline reader."""
import base64
import hashlib
from pathlib import Path
import re
import subprocess
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from aidllvm import emit
from check import compile_source
from syntax import AidError
from verification.wasm import SCRIPT


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def main():
    doc = ROOT / 'AID-Language-0.1.md'
    md = doc.read_text(encoding='utf-8')
    reader = doc.with_suffix('.html').read_text(encoding='utf-8')
    require('## 08.' in md, 'missing project boundary')
    source = md.split('## 08.')[0]
    names = set()
    for snippet in re.findall(r'^```aid\n(.*?)^```', source, re.S|re.M):
        if 'broken(' in snippet:
            require(snippet == (ROOT/'verification/broken.aid').read_text(), 'bad example drift')
            try:
                compile_source(snippet)
            except AidError as ex:
                require(ex.code == 'E32', 'unexpected rejection')
            else:
                raise ValueError('negative example accepted')
            continue
        mod = compile_source(snippet)
        names.update(mod.procs)
        for t in ['aarch64', 'riscv64', 'x86_64']:
            emit(compile_source(snippet,t).ir,t)
        if 'ipc_extra(' in snippet:
            require(mod.ir == (ROOT/'verification/ipc.ll').read_text(), 'IPC example drift')
    require(names == set('ipc_extra post_signal ring_bytes distance byte_count peek'.split()),
            'different snippets in document')
    asm = re.search(r'^```asm\n(.*?)^```', source, re.S|re.M)[1]
    require(' '.join(asm.split()) in ' '.join((ROOT/'verification/asm/ring.aarch64.s').read_text().split()),
            'assembly excerpt disagrees with saved listing')
    require('@@' not in reader and '<!--IPC_DEMO-->' not in reader, 'unfinished template')
    ids = re.findall(r'\bid="([^"]+)"',reader)
    require(len(ids)==len(set(ids)), 'duplicate HTML id')
    for href in re.findall(r'href="#([^"]+)"', reader):
        require(href in ids, 'missing anchor: ' + href)
    require(len(re.findall('<h2 ',reader)) == 15, 'incomplete book')
    for script in re.findall(r'<script>(.*?)</script>',reader,re.S):
        subprocess.run(['node','--check'],input=script,text=True,check=True)
    data = base64.b64decode(re.search(r'atob\("([a-zA-Z0-9+/=]+)"\)',reader)[1], validate=True)
    subprocess.run(['node','-e',SCRIPT],input=data,check=True)
    print('PASS 6 procedures, E32, assembly excerpt, 15 chapters, HTML anchors, JS syntax')
    print('Embedded Wasm SHA-256:',hashlib.sha256(data).hexdigest())


if __name__ == '__main__':
    main()
