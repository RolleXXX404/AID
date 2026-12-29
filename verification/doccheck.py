"""Check executable snippets, the displayed assembly and the offline reader."""
import base64
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from aidllvm import emit
from check import compile_source
from diagnostics import diagnostic
from flow import render
from model import run
from syntax import AidError
from verification.wasm import SCRIPT


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def snippets(name, language):
    source = (ROOT / 'docs' / name).read_text(encoding='utf-8')
    return re.findall(r'^```' + language + r'\n(.*?)^```', source, re.S | re.M)


def check_guides():
    links = 0
    for folder in (ROOT, ROOT / 'docs', ROOT / 'docs/brand', ROOT / 'verification'):
        for path in folder.glob('*.md'):
            source = path.read_text(encoding='utf-8')
            inline = re.findall(r'\]\((?!https?:)([^)]+)\)', source)
            html = re.findall(r'<(?:a|img)\b[^>]*?\b(?:href|src)="(?!https?:)([^"]+)"', source)
            for link in inline + html:
                name, _, anchor = link.partition('#')
                target = path.parent / name if name else path
                require(target.exists(), f'{path.name}: missing {link}')
                if anchor:
                    headings = re.findall(r'^#+ (.+)$', target.read_text(encoding='utf-8'), re.M)
                    ids = [re.sub(r'[^\w -]', '', s.lower()).replace(' ', '-') for s in headings]
                    require(anchor in ids, f'{path.name}: missing heading {link}')
                links += 1
    for name in ('aid.svg', 'header.svg'):
        root = ET.parse(ROOT / 'docs/brand' / name).getroot()
        require(root.tag == '{http://www.w3.org/2000/svg}svg' and 'viewBox' in root.attrib,
                f'{name}: missing SVG viewBox')
    sample, pick = snippets('../README.md', 'aid')
    formula, = snippets('../README.md', 'aid-matrix')
    transform, = snippets('matrix.md', 'aid-matrix')
    fixture = ROOT / 'verification/research/matrix/cases/transform.aid'
    require(fixture.read_text(encoding='ascii') == transform, 'matrix example drift')
    require(' '.join(formula.split()) in ' '.join(transform.split()), 'matrix README formula drift')
    try:
        compile_source(transform)
    except AidError:
        pass
    else:
        raise ValueError('matrix syntax escaped the opt-in driver')
    print('PASS matrix guide: same formula and fixture, isolated from the default grammar')
    picker = compile_source(pick)
    for words, value in [([9, 8, 2], 12), ([4, 5, 6, 7], 0)]:
        chosen = run(picker, 'pick_ready', [[10, 11, 12, 13], {'reads': words}])
        events = [['acquire', 's']] * len(words) + ([['read', 'a', 2]] if value else [])
        require(chosen['result'] == value and chosen['events'] == events, 'README retry mismatch')
    try:
        compile_source(pick.replace('return a[n.index]', 'n = acquire(s); return a[n.index]'))
    except AidError as ex:
        require(ex.code == 'E91', 'stale cast must fail with E91')
    else:
        raise ValueError('README retry allowed a stale cast')
    source = (ROOT / 'examples/completion.aid').read_text(encoding='utf-8')
    require(sample.split() == source[source.index('proc '):].split(), 'README example drift')
    mod = compile_source(sample)
    for v0, status, head in [(42, 0, 8), (43, 3, 7)]:
        entry = dict(row=[3, 0, 42, 0], head=7, next=8)
        out = run(mod, 'accept_cqe', [entry, 3, 0, v0, 0])
        require((out['result'], out['receipts']['c']['head']) == (status, head),
                'README confirmation mismatch')
    try:
        compile_source(sample.replace('guard c[2] == v0 else { retain c -> 3; }', ''))
    except AidError as ex:
        require(ex.code == 'E38', 'README negative example did not produce E38')
    else:
        raise ValueError('incomplete README confirmation accepted')
    print('PASS README examples: consume, retain, retry, exhaustion, E38, E91 and SVG assets')
    clamp, = snippets('postconditions.md', 'aid')
    require(clamp == (ROOT / 'examples/contracts/bounds.aid').read_text(encoding='ascii'),
            'postcondition example drift')
    require(run(compile_source(clamp), 'clamp', [4097])['result']==4096,
            'wrong clamp example result')
    forward, = snippets('multiple.md','aid')
    require(forward in (ROOT / 'examples/protocol/forward.aid').read_text(encoding='ascii'),
            'ordered resource example drift')
    record, = snippets('records.md','aid')
    require(record in (ROOT / 'examples/protocol/dispatch.aid').read_text(encoding='ascii'),
            'record declarations drift')
    for guide, name, releases in (('start.md', 'relay', [('output',9),('input',6)]),
                                  ('protocol.md', 'fanout', [('dst',10),('log',0),('src',41)])):
        file = f'examples/contracts/{name}.aid'
        module = compile_source((ROOT / file).read_text(encoding='ascii'))
        script, = [s for s in snippets(guide,'bash') if f'run {file} --proc {name}' in s]
        args, = re.findall(r"--args '([^']+)'",script)
        out = run(module,name,json.loads(args))
        require([(row[1],row[2]) for row in out['events'] if row[0]=='release']==releases,
                f'{name} guide release mismatch')
        require(out['variant'].endswith('.Ok'), f'{name} status mismatch')
    print('PASS protocol guides: clamp proof, forward, dispatch declarations, relay and fanout releases')
    cell,successor,prefix=snippets('systems.md','aid')[:3]
    for example, fragment in [('layout',cell),('calls',successor)]:
        require(fragment in (ROOT / 'examples/systems'/f'{example}.aid').read_text(encoding='ascii'),
                f'{example} guide drift')
    require(run(compile_source(prefix),'prefix',[[5,7,9,11],2])['result']==12,'prefix guide drift')
    definitions,get,opcode,read=snippets('choices.md','aid')
    require(definitions in (ROOT/'examples/systems/values.aid').read_text(encoding='ascii'),'value guide drift')
    require(run(compile_source(get),'get',[[8,7,6,5],3])['result']==5,'smart cast guide drift')
    require(run(compile_source(opcode),'opcode',['Mode.Wait'])['result']==29,'when guide drift')
    require(run(compile_source(read),'read_lane',[2,19])['events']==[['acquire','s']],'speculative when read')
    print('PASS systems guides: layout, function, loop, casts and lazy when')
    lib,app=snippets('modules.md','aid')
    for name,fragment in [('math',lib),('main',app)]:
        require(fragment==(ROOT/'examples/modules'/f'{name}.aid').read_text(encoding='ascii'),
                f'{name} module guide drift')
    linked=compile_source(lib+'\n'+app)
    require([run(linked,'next_or_zero',[n])['result'] for n in (4095,4096)]==[4096,0],
            'call contract guide drift')
    increment,=snippets('ownership.md','aid')
    owner=compile_source(increment)
    for n in (0,41,2**64-1):
        trial=run(owner,'increment',[dict(key=9,count=n)])
        require(trial['result']==int(n==2**64-1) and trial['objects']['c']==dict(key=9,count=min(n+1,2**64-1)),
                'ownership example drift')
    print('PASS module and ownership guides: two files, borrow, drop, snapshots and overflow')
    poll, sample = snippets('retry.md', 'aid')
    require(sample == (ROOT / 'verification/sample.aid').read_text(encoding='ascii'), 'sample drift')
    observed = compile_source(sample)
    for history, expected in [([6], 7), ([20, 14, 9, 0], 1), ([7, 7, 7, 7], 7)]:
        result = run(observed, 'sample', [dict(reads=history)])
        require(
            result['result'] == expected and result['events'] == [['acquire', 's']] * len(history),
            'sample retry result or read count',
        )
    require(poll in (ROOT / 'examples/systems/retry.aid').read_text(encoding='ascii'), 'retry guide drift')
    retry = compile_source(poll)
    for ready, expected in [([1], 0), ([0, 0, 0, 1], 0), ([0, 0, 0, 0], 1)]:
        answer = run(retry, 'try_offer', [dict(row=[9], tail=41, next=42), dict(reads=ready), 7])
        require(
            answer['result'] == expected and answer['slots']['q']['tail'] == 42 - expected, 'retry mismatch'
        )
        require(
            sum(x[0] == 'acquire' for x in answer['events']) == len(ready), 'unexpected retry read count'
        )
    print('PASS do-when-exhausted guide: first, last and exhausted traces')
    (strengthened,) = snippets('observations.md', 'aid')
    require(compile_source(strengthened).ir == observed.ir, 'sample contract changed its IR')
    (expected,) = snippets('observations.md', 'json')
    try:
        compile_source(poll.replace('when current == 0', 'when current != 0'))
    except AidError as ex:
        require(
            ex.code == 'E72' and all(ex.counterexample[k] == v for k, v in json.loads(expected).items()),
            'incorrect history counterexample in guide',
        )
    else:
        raise ValueError('inverted retry accepted')
    print('PASS history guide: unchanged sample IR and inverted ready=[0] witness')
    ordered, = snippets('before.md', 'aid')
    require(ordered in (ROOT / 'verification/lab/Snapshot.aid').read_text(encoding='ascii'),
            'snapshot order guide drift')
    require(run(compile_source(ordered), 'snapshot', [1, 42])['events'] ==
            [['acquire', 'epoch'], ['acquire', 'payload']], 'unexpected order in snapshot guide')
    wire, pair = snippets('wire.md', 'aid')
    require(wire in (ROOT / 'examples/wire/msg_info.aid').read_text(encoding='utf-8'),
            'wire schema drift')
    require(run(compile_source(pair), 'endpoints', [0xdeadbeef])['result'] == 0xde0000ef,
            'wrong Pair example result')
    route, = snippets('joins.md', 'aid')
    joined = compile_source(route)
    require(joined.ir.count('phi i64') == 1, 'expected a joined field')
    for mode in (0, 1, 2):
        slot = dict(row=[9, 9], tail=42, next=43)
        out = run(joined, 'route', [slot, 111, mode])
        expected = slot if mode == 2 else dict(row=[28 + mode, 111], tail=43, next=43)
        require(out['slots']['q'] == expected and out['result'] == (2 if mode == 2 else 0),
                'wrong joined example result')
    module = compile_source((ROOT / 'examples/memory.aid').read_text(encoding='utf-8'))
    text = render(module.procs['byte_count'], module.graphs['byte_count'])
    require(snippets('compiler.md', 'text') == [text + '\n'], 'flow example drift')
    broken = 'verification/broken.aid'
    source = (ROOT / broken).read_text(encoding='utf-8')
    try:
        compile_source(source)
    except AidError as ex:
        actual = json.loads(diagnostic(broken, source, ex, 'json'))
        require(actual == json.loads(snippets('compiler.md', 'json')[0]), 'JSON diagnostic drift')
    else:
        raise ValueError('negative example accepted')
    print(f'PASS {links} local documentation links, wire, CFG, flow and JSON examples')


def main():
    check_guides()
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
