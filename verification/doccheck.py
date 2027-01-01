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
from syntax import AidError,lex
from verification.wasm import SCRIPT


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def snippets(name, language):
    source = (ROOT / 'docs' / name).read_text(encoding='utf-8')
    return re.findall(r'^```' + language + r'\n(.*?)^```', source, re.S | re.M)


def examples(guide, *markers, language='aid'):
    """Require a one-to-one match, independent of the order of the sections."""
    blocks = snippets(guide, language)
    chosen = []
    for marker in markers:
        hits = [i for i, body in enumerate(blocks) if marker in ' '.join(body.split())]
        require(len(hits) == 1, f'{guide}: expected one block for {marker!r}, found {len(hits)}')
        chosen.append(hits[0])
    require(
        len(chosen) == len(set(chosen)) == len(blocks), f'{guide}: ambiguous or untested {language} example'
    )
    return tuple(blocks[i] for i in chosen)


def family_examples(brief, full, prefix):
    root = ROOT / 'verification/families'
    reference = compile_source((root / 'copy.aid').read_text('ascii'))
    documented = compile_source(full)
    require(
        len(documented.procs['copy'].ensures) == 65 and reference.ir == documented.ir,
        'copy: expected 64 checked words and the count',
    )
    head, rest = full.split('ensures', 1)
    _, body = rest.rsplit('] {', 1)
    short = compile_source(head + brief + ' {\n' + body)
    require(short.ir == reference.ir, 'copy: summary changed code')
    from postcheck import render_clause

    def claims(mod):
        fn = mod.procs['copy']
        return [render_clause(x, fn) for x in fn.ensures]

    require(
        claims(short) == claims(documented)[:-1] == claims(reference)[:-1],
        'copy: README or full contract changed a word',
    )
    before = list(range(64))
    values = list(range(400, 460))
    for mod in (short, documented, reference):
        out = run(mod, 'copy', [before, values])
        require(out['result'] == 60 and out['objects']['dst'] == before[:4] + values, 'wrong copy example')
    source = (root / 'prefix.aid').read_text('ascii')

    def tokens(text):
        return ' '.join(t.s for t in lex(text) if t.s != '<eof>')

    require(tokens(source).count(tokens(prefix)) == 1, 'history example does not match the tested rule')
    sample = compile_source(source)
    for words, status in [([0] * 4, 1), ([0, 0, 0, 12, 12], 0), ([12, 42], 2)]:
        out = run(sample, 'sample', [dict(reads=words), 9])
        require(out['result'] == status, 'unexpected history example result')
    print('PASS all families: 64 buffer words, count, exhaustion, success and changed tag')


def check_fragments():
    """Make the surrounding inputs and effects explicit for fragment-only guides."""
    (copy,) = examples('loops.md', 'proc copy(')
    m = compile_source(copy)
    row = run(m, 'copy', [[19] * 64, list(range(60))])
    require(row['objects']['dst'] == [19] * 4 + list(range(60)), 'displaced store guide drift')
    (size,) = examples('mosaic.md', 'proc payload_words(')
    m = compile_source(size)
    for args, expected in [([1, 39], 0), ([1, 40], 2), ([65536, 524320], 131072)]:
        require(run(m, 'payload_words', args)['result'] == expected, 'derived byte bound drift')
    for guards in examples('guards.md', 'guard n >=', 'guard n in'):
        m = compile_source('proc f(n:u32)->u32 uses[]{' + guards + 'return n;}')
        require(m.ir.count('br i1') == 1, 'missed capacity optimization')
        for n in (0, 1, 3, 4, 255, 256, 512):
            require(run(m, 'f', [n])['result'] == (n if n in (1, 4, 256) else 0), 'capacity example drift')
    lookup, sample = examples('intervals.md', 'proc lookup(', 'proc sample(')
    m = compile_source(lookup)
    values = [11, 22, 33, 44]
    for n in (0, 1, 3, 4, 5):
        answer = run(m, 'lookup', [dict(head=n, flags=0), values])
        require(answer['result'] == (11*n if 1 <= n <= 4 else 0), 'wrong one-based lookup')
    m = compile_source(sample)
    for history, expected in (([5, 0, 4], 44), ([0, 5, 6, 9], 7)):
        answer = run(m, 'sample', [dict(reads=history), values])
        require(answer['result'] == expected, 'wrong retry interval')
    (checks,) = examples('harbor.md', 'guard s.head in')
    m = compile_source('record R { head:u32; tail:u32; } proc f(s:loan R)->u32 uses[read(s)]{'
                       + checks + 'return 1 + (4 - s.head) + (3 - s.tail);}')
    for h in range(6):
        for t in range(5):
            answer = run(m, 'f', [dict(head=h, tail=t)])
            require(answer['result'] == (8-h-t if 1 <= h <= 4 and 1 <= t <= 3 else 0),
                    'wrong Harbor cursor boundaries')
    (ark,) = examples('ark.md', 'reads(ready) == 4')
    negative = (
        'proc f(ready:signal<u32>)->u32 uses[acquire(ready)] ensures ['
        + ark
        + '] {'
        + ('do limit 4 {let x=acquire(ready);} when x==0 exhausted return 2;return 0;}')
    )
    try:
        compile_source(negative)
    except AidError as ex:
        require(
            ex.code == 'E72' and ex.counterexample['observations']['ready'] == ['0'] * 4,
            'invalid Ark example',
        )
    else:
        raise ValueError('Ark negative reachability probe was accepted')
    last, earlier = examples('scope.md', 'result != Readout.Busy', 'reads(meta) > reads(clock)')
    scope = (
        'error Readout:u32{Ready=0;Busy=1;}proc f(meta:signal<u64>,clock:signal<u64>)->Readout '
        'uses[acquire(meta),acquire(clock)] ensures [' + last + ',' + earlier + '] {'
        'do limit 2 {let m=acquire(meta);}when m==0 exhausted return Readout.Busy;'
        'let x=acquire(clock);let confirm=acquire(meta);return Readout.Ready;}'
    )
    require(
        run(compile_source(scope), 'f', [dict(reads=[0, 5, 0]), 42])['result'] == 0, 'scope prefix drift'
    )
    order, color = examples('vesper.md', 'Submit.BadPlane', 'bits(dst[7]')
    submit = (
        'record Request{id:u32;plane:u32;}error Submit:u32{BadPlane=1;Overflow=2;Wrong=3;}'
        'proc f(src:loan Request,epoch:signal<u32>)->Submit uses[read(src),acquire(epoch)] ensures ['
        + order
        + '] {'
        'let first=acquire(epoch);guard acquire(epoch)==src.id else return Submit.Wrong;'
        'guard src.plane<4 else return Submit.BadPlane;return Submit.Overflow;}'
    )
    require(
        run(compile_source(submit), 'f', [dict(id=4, plane=2), 4])['result'] == 2, 'Vesper priority drift'
    )
    pixel = (
        'proc f(dst:edit view<u32,8>,src:loan view<u32,8>)->u32 uses[read(dst),write(dst),read(src)] '
        'ensures [' + color + '] {let x=src[7];dst[7]=0xff000000 | bits(x,16,8) | (x & 0xff00) | '
        '(bits(x,0,8) << 16);return 0;}'
    )
    result = run(compile_source(pixel), 'f', [[0] * 8, [0x123456] * 8])
    require(result['objects']['dst'][7] == 0xFF563412, 'Vesper color drift')
    from verification.research.matrix.law import specialize as math_law

    (expr,) = examples('matrix-fusion.md', 'out[d:Dst]', language='aid-matrix')
    law = math_law(
        'matrix f<Src=3,Dst=3>(x:loan view<u32,Src>,w:loan view<u32,Src,Dst>,'
        'bias:loan view<u32,Dst>,out:edit view<u32,Dst>)->u32 uses[read(x),read(w),read(bias),write(out)]{'
        'guard max(x)<=255 && max(w)<=255 else return 1;guard max(bias)<=255 else return 2;'
        'Math{' + expr + '}return 0;}'
    )
    args = dict(x=[10, 20, 30], w=[0, 0, 1, 1, 0, 0, 0, 1, 0], bias=[1, 2, 3], out=[42] * 3)
    require(law.evaluate(args) == (0, {'out': [21, 32, 13]}), 'composed matrix formula drift')
    print('PASS contextual examples: guards, loops, Mosaic, Ark, Scope, Vesper and matrix fusion')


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
    sample, pick, brief = examples('../README.md','proc accept_cqe(', 'proc pick_ready(', 'all i in 4..64')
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
    normalize, = examples('internal.md', 'internal proc normalize(')
    require(normalize == (ROOT / 'examples/arithmetic/normalize.aid').read_text('ascii'),
            'internal procedure example drift')
    actual = run(compile_source(normalize), 'process', [list(range(64))])
    require(actual['objects']['data'] == [x / 2 for x in range(64)]
            and len(actual['events']) == 128, 'wrong internal procedure result or event count')
    print('PASS internal procedure guide: mutable call, 64 input and output words')
    sliced, = examples('slices.md','proc copy_at(')
    header = (ROOT / 'examples/systems/slices.aid').read_text('ascii').split('proc copy_at(')[0]
    copying = compile_source(header + sliced)
    for offset, code, dst in ((2, 0, [0,0,0,30,40]), (2**64-1, 1, [0]*5)):
        answer = run(copying, 'copy_at', [[10,20,30,40,50],offset,[0]*5,3])
        require(answer['result']==code and answer['objects']['dst']==dst, 'slice guide mismatch')
        require(len(answer['events']) == (0 if code else 4), 'unexpected slice memory access')
    print('PASS checked subranges, success and full u64 refusal before a load')
    clamp,copy,prefix_rule=examples('postconditions.md','proc clamp(','proc copy(','all i in 0..TRIES')
    family_examples(brief,copy,prefix_rule)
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
    cell,successor,prefix=examples('systems.md','struct Cell layout','fn successor(','proc prefix(')
    for example, fragment in [('layout',cell),('calls',successor)]:
        require(fragment in (ROOT / 'examples/systems'/f'{example}.aid').read_text(encoding='ascii'),
                f'{example} guide drift')
    require(run(compile_source(prefix),'prefix',[[5,7,9,11],2])['result']==12,'prefix guide drift')
    definitions,get,opcode,read,lookup=examples(
        'choices.md','const FIRST:', 'proc get(', 'proc opcode(', 'proc read_lane(', 'proc lookup('
    )
    require(definitions in (ROOT/'examples/systems/values.aid').read_text(encoding='ascii'),'value guide drift')
    require(run(compile_source(get),'get',[[8,7,6,5],3])['result']==5,'smart cast guide drift')
    require(run(compile_source(opcode),'opcode',['Mode.Wait'])['result']==29,'when guide drift')
    require(run(compile_source(read),'read_lane',[2,19])['events']==[['acquire','s']],'speculative when read')
    indexed = compile_source(lookup)
    require([run(indexed,'lookup',[k, [10,11,12,13]])['result'] for k in range(5)] == [10,9,12,13,9],
            'when range or list drift')
    flags, threshold, saved, division, captured, selection, channel = examples(
        'boolean.md', 'proc toggle(', 'proc above(', 'proc fetch(', 'proc quotient(',
        'proc fetch_ready(', 'proc selected(', 'proc select_channel('
    )
    toggler, above = compile_source(flags), compile_source(threshold)
    for bit in (True, False):
        require(run(toggler, 'toggle', [bit])['result'] is not bit, 'boolean result drift')
    for n, d in ((10, 0), (12, 4), (7, 4)):
        require(run(above, 'above', [n,d])['result'] is (d != 0 and n // d > 2), 'boolean guard drift')
    quotient = compile_source(division)
    for divisor, expected in ((2, [-3, -1]), (0, [7, 7]), (-1, [7, 7])):
        results = [run(quotient, 'quotient', [-7, [divisor], bit])['result'] for bit in (True, False)]
        require(results == expected, 'boolean join changed checked division')
    channels = compile_source(channel)
    for primary in (False, True):
        for backup in (False, True):
            for main in (False, True):
                for i in (0, 3, 4):
                    take = i < 4 and (primary if main else backup)
                    args = [i, main, primary, backup, [10, 11, 12, 13]]
                    out = run(channels, 'select_channel', args)
                    require(out['result'] == (10 + i if take else 9) and len(out['events']) == int(take),
                            'channel selection or read count changed')
    fetch = compile_source(saved)
    require([run(fetch,'fetch',[i,[5,6,7,8]])['result'] for i in (0,3,4)] == [5,8,9],
            'saved boolean bound drift')
    ready = compile_source(captured)
    selected = compile_source(selection)
    table = [5, 6, 7, 8]
    for i in (0, 1, 2, 3, 4, 2**32-1):
        trial = run(ready, 'fetch_ready', [dict(reads=[i]), table])
        require(trial['result'] == (table[i] if i < 4 else 9)
                and trial['events'].count(['acquire', 's']) == 1, 'when capture or read history drift')
        result = run(selected, 'selected', [i, table])
        require(result['result'] == (table[i] if i in (1, 3) else 9)
                and len(result['events']) == int(i in (1, 3)), 'when flag or guarded lookup drift')
    print('PASS systems guides: layout, function, loop, casts and lazy when')
    lib,app=examples('modules.md','module math {','use math::LIMIT;')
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
    poll,sample=examples('retry.md','proc try_offer(','proc sample(')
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
    wire,pair=examples('wire.md','wire MsgInfo ','wire Pair ')
    require(wire in (ROOT / 'examples/wire/msg_info.aid').read_text(encoding='utf-8'),
            'wire schema drift')
    require(run(compile_source(pair), 'endpoints', [0xdeadbeef])['result'] == 0xde0000ef,
            'wrong Pair example result')
    check_fragments()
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
