"""Assemble a private, ABI-driven Harbor variant from verified local sources only."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from check import compile_source
from objectinfo import require
from proof_profile import Session
from tool_reports import parse, same
from verification.c11 import exercise
from verification.frontend import ROOT
from verification.harbor import read_case
from verification.harbor.graph import compare_trace
from verification.harbor.host import prepare, table
from verification.harbor.intervals import change, variants
from verification.native import native_target

HERE = Path(__file__).resolve().parent


def execute(folder, *cmd, expected=0, capture=False, timeout=180):
    job = subprocess.run(
        cmd,
        cwd=folder,
        env=dict(os.environ, AID_ROOT=str(ROOT), PYTHONDONTWRITEBYTECODE='1'),
        timeout=timeout,
        capture_output=capture,
    )
    require(
        job.returncode == expected and not job.stderr,
        f'{cmd[0]} returned {job.returncode}: {str(job.stderr)[:200]}',
    )
    return job.stdout


def stage(source, dest, files, code):
    require(not dest.resolve().is_relative_to(source.resolve()), 'keep external inputs intact')
    require(
        __debug__ and not os.getenv('PYTHONOPTIMIZE'), 'run the supplied checks with assertions enabled'
    )
    dest.mkdir()
    with TemporaryDirectory() as work:
        initial = Path(work) / 'original'
        prepare(source, initial)
        # Exclude old binaries, custom journal replayer and duplicate graph enumerator.
        shutil.copytree(initial / 'web', dest / 'web')
        (dest / 'tools').mkdir()
        for name in ('build.sh', 'rings.c', 'verify.py', 'browser.py', 'site.py'):
            shutil.copyfile(initial / 'tools' / name, dest / 'tools' / name)

    spec = parse(files['src/port.json'])
    spec['actions'] = 'Op'
    # Deliberately invert the JSON keys. Offsets must follow the generated ABI.
    spec['fields'] = dict(reversed(list(spec['fields'].items())))
    (dest / 'src').mkdir()
    (dest / 'src/port.json').write_text(
        json.dumps(spec, ensure_ascii=False, indent=2) + '\n', encoding='utf-8'
    )
    for name, text in code.items():
        (dest / f'src/{name}.aid').write_text(text, encoding='utf-8')

    model = compile_source(code['port'])
    commands = {n: t.s for t, n in model.domains['Op'].variants}
    checks = dest / 'tools/verify.py'
    s = change(
        checks.read_text(),
        "replay('operate',*cmd,status=0)",
        "replay('operate',*cmd,'--graph','--policy','pilot',status=0)",
    )
    checks.write_text(change(s, "spec['actions'][k]", "result['actions'][k]"))

    rings = dest / 'tools/rings.c'
    s = rings.read_text()
    start = s.index('seq[]={') + len('seq[]={')
    stop = s.index('};', start)
    raw = re.sub(r'//[^\n]*', '', s[start:stop])
    codes = [int(x) for x in raw.split(',') if x.strip()]
    require(len(codes) == 28, 'unexpected SPSC workload')
    words = [f'Aid_Op_{commands[k]}' for k in codes]
    label = '\n' + ',\n'.join('    ' + ', '.join(words[i : i + 4]) for i in range(0, len(words), 4)) + '\n'
    rings.write_text((s[:start] + label + s[stop:]).replace('AID x86-64', 'AID ' + native_target()))

    browser = dest / 'tools/browser.py'
    s = browser.read_text()
    start = s.index('    args=', s.index('def archive('))
    stop = s.index('def ui(', start)
    verify = """    # Validate exactly the downloaded bytes with the public CLI.
    cmd=[os.environ['AID_ROOT']+'/aid','model','src/port.aid','--spec','src/port.json',
         '--step',mode,'--watch','law=inventory','--rust','--session']
    job=sp.run([*cmd,file],capture_output=True,timeout=90)
    assert job.returncode==int(mode!='operate') and not job.stderr,job.stderr
    report=json.loads(job.stdout)
    assert report['history_verified'] and report['spec_hash_supplied']
    assert report['original']==json.loads(file.read_bytes())
    assert report['original']['history'][-1]['law']=={'gap':1,'blind':2,'operate':0}[mode]
    if mode=='operate':assert report['can_stop']
    with tempfile.TemporaryDirectory() as td:
        edited=Path(td)/'wrong.json'
        copy=json.loads(file.read_bytes())
        copy['position']=0
        copy['history'][-1]['state']['amber']^=1
        edited.write_text(json.dumps(copy))
        bad=sp.run([*cmd,edited],capture_output=True,timeout=90)
        assert bad.returncode==2 and b'saved history differs at frame' in bad.stderr and not bad.stdout
"""
    browser.write_text(s[:start] + verify + s[stop:])

    site = dest / 'tools/site.py'
    site.write_text(
        change(
            site.read_text(), 'bundle.update(spec=', "bundle['operate'].pop('graph')\nbundle.update(spec="
        )
    )
    index = dest / 'web/index.html'
    index.write_text(change(index.read_text(), 'AID · e3d5337', 'AID · Wasm ABI'))
    print(
        'PASS Op from the source, reversed field keys, 28 named SPSC codes, public journal verifier',
        flush=True,
    )
    return model, commands


def build(dest):
    (dest / 'reports').mkdir()
    execute(dest, 'bash', 'tools/build.sh', timeout=480)
    execute(dest, sys.executable, '-B', '-u', 'tools/verify.py', timeout=400)
    result = execute(dest, './build/rings', timeout=60, capture=True)
    (dest / 'reports/rings.json').write_bytes(result)
    print('PASS three-thread trial', parse(result), flush=True)


def replay_rows(dest, files, model):
    reports = dest / 'reports'
    graph = parse((reports / 'operate.json').read_bytes())
    spec = parse((dest / 'src/port.json').read_bytes())
    require(graph['status'] == 'closed' and graph['action_enum'] == 'Op', 'named search did not close')
    require(graph['policy']['status'] == 'terminates', 'incomplete recovery')
    require(
        list(spec['fields']) == [f.name.s for f in reversed(model.records['Pier'].fields)],
        'control must reverse the JSON keys',
    )
    require(
        same(parse((reports / 'rings.json').read_bytes()), parse(files['reports/rings.json'])),
        'different SPSC counts',
    )
    expected = compare_trace(files, model, graph)
    layout = next(
        item
        for item in parse((dest / 'build/wasm32/abi.json').read_bytes())['records']
        if item['name'] == 'Pier'
    )
    columns = [f['name'] for f in layout['fields']]
    require(
        layout['bytes'] == 36
        and all(f['offset'] == 4 * i and f['type'] == 'u32' for i, f in enumerate(layout['fields'])),
        'the independent fixture requires nine consecutive words',
    )
    data = bytearray()
    actions = graph['actions']

    def append(state, n, impl):
        data.extend(struct.pack('<12I', *(state[k] for k in columns), n, impl, 0))

    for state in graph['graph']['states']:
        for op in [*actions.values(), 0, 13, 2**32 - 1]:
            append(state, op, 0)
    for i, step in enumerate(('gap', 'blind'), 1):
        trace = parse((reports / f'{step}.json').read_bytes())['trace']
        require(
            same(trace['states'], parse(files[f'reports/{step}.json'])['trace']['states']),
            'unexpected states',
        )
        for s, label in zip(trace['states'][:-1], trace['actions'], strict=True):
            append(s, actions[label], i)
    (reports / 'inputs.bin').write_bytes(data)
    (reports / 'outputs.bin').write_bytes(expected)
    targets = [native_target() + ' native', 'wasm32 Node']
    with TemporaryDirectory() as work:
        d = Path(work)
        table(dest, d)
        for t in ('aarch64', 'riscv64', 'x86_64'):
            obj = dest / 'build' / t / 'module.o'
            require(obj.read_bytes() == files[f'build/{t}/module.o'], f'different O3 port for {t}')
            (d / 'module.h').write_bytes(obj.with_suffix('.h').read_bytes())
            exercise(d, t, [obj], True, native_target(), driver=HERE / 'rows.c')
            targets.append(t + ' QEMU user')
    require(
        (dest / 'build/wasm32/module.wasm').read_bytes() == files['build/wasm32/module.wasm'],
        'different O3 guest',
    )
    execute(dest, 'node', HERE / 'rows.mjs')
    counts = dict(
        states=graph['states'],
        accepted=graph['transitions'],
        blocked=graph['attempts'] - graph['transitions'],
        depth=graph['depth'],
        pilot_steps=graph['policy']['histogram'],
        max_pilot_steps=graph['policy']['max_steps'],
        invalid=3 * graph['states'],
        negative_steps=len(data) // 48 - graph['states'] * (len(actions) + 3),
        targets=targets,
        rows=len(data) // 48,
        output_bytes=len(expected),
        sha256=sha256(expected).hexdigest(),
    )
    require(
        same(counts, {**parse(files['reports/cross.json']), 'targets': targets}), 'invalid row metadata'
    )
    (reports / 'cross.json').write_text(json.dumps(counts, indent=2) + '\n')
    print(
        'PASS single graph supplies the 4801 inputs and pilot histogram. Same O3 object on every target.',
        flush=True,
    )


def bind_page(dest, commands):
    p = dest / 'web/app.js'
    text = p.read_text()
    i = text.index('const $=node,')
    j = text.index('const load=', i)
    bridge = (ROOT / 'library/wasm_records.mjs').read_text(encoding='ascii')
    wasm = (dest / 'build/wasm32/module.mjs').read_text(encoding='ascii')
    fragment = re.sub(r'^export ', '', bridge + '\n' + wasm, flags=re.M)
    require('</script' not in fragment.lower(), 'unexpected markup in host code')
    names = text[text.index('names=', i) : text.index('\n', i)]
    labels = ','.join('Op.' + name for name in commands.values())
    host = (
        """const AidHost=(()=>{
"""
        + fragment
        + """
  return {abi, instantiate, recordAt, enumCodes};
})();
const $=node, spec=bundle.spec;
const memory=new WebAssembly.Memory({initial:1});
const stateView=AidHost.recordAt(AidHost.abi,memory,'Pier',64);
const Op=AidHost.enumCodes(AidHost.abi,spec.actions);
const keys=stateView.names;
const {read,write}=stateView;
const wasm=Uint8Array.from(atob(bundle.wasm),ch=>ch.charCodeAt(0));
const f=AidHost.instantiate(new WebAssembly.Module(wasm),memory);
const uiCodes=["""
        + labels
        + """];
const uiPosition=new Map([0,...uiCodes].map((n,i)=>[n,i]));
const """
        + names
        + '\n'
    )
    rest = text[j:]
    rest = change(rest, 'f[n](64,', 'f[n](stateView.ptr,')
    rest = change(rest, 'f[mode](64,', 'f[mode](stateView.ptr,')
    rest = change(rest, 'f.inventory(64)', 'f.inventory(stateView.ptr)')
    rest = change(rest, 'const code=j+1;', 'const code=uiCodes[j];')
    rest = change(rest, 'data-c="${j+1}"', 'data-c="${uiCodes[j]}"')
    rest = change(rest, "verbs[at(s,'pilot')]", "verbs[uiPosition.get(at(s,'pilot'))]")
    rest = rest.replace('[code]', '[uiPosition.get(code)]')
    rest = re.sub(r'code===(\d+)\b', lambda m: 'code===Op.' + commands[int(m[1])], rest)
    rest = change(rest, '[2,3,4,5].includes(code)', '[Op.Claim,Op.Lift,Op.Send,Op.Confirm].includes(code)')
    rest = change(
        rest,
        "format:'harbor.session',version:1,",
        "format:'aid.session',version:1,spec_sha256:bundle.operate.spec_sha256,initial:0,watch:{law:'inventory'},",
    )
    rest = change(
        rest,
        'на x86-64, Wasm и в QEMU для AArch64 и RV64',
        'на ' + native_target() + ', Wasm и в QEMU для AArch64, RV64 и x86-64',
    )
    p.write_text(text[:i] + host + rest)
    execute(dest, sys.executable, '-B', 'tools/site.py')
    page = (dest / 'Harbor.html').read_bytes()
    require(
        b'harbor.session' not in page
        and b"format:'aid.session'" in page
        and b'Object.keys(spec.fields)' not in page,
        'stale host adapter',
    )
    print('PASS offline application', len(page), sha256(page).hexdigest(), flush=True)


def check_sessions(dest, files):
    execute(dest, sys.executable, '-B', 'tools/browser.py', timeout=420)
    reports = dest / 'reports'
    for mode, peer, n, first in [
        ('operate', 'blind', 22, 14),
        ('gap', 'gap', 6, 2),
        ('blind', 'blind', 10, 10),
    ]:
        path = reports / f'session-{mode}.json'
        journal = parse(path.read_bytes())
        baseline = parse(files[f'reports/session-{mode}.json'])
        require(
            journal['format'] == 'aid.session'
            and journal['mode'] == mode
            and all(same(journal[key], baseline[key]) for key in ('commands', 'history', 'position')),
            'browser actions or states differ',
        )
        require(
            journal['source_sha256'] == sha256((dest / 'src/port.aid').read_bytes()).hexdigest()
            and journal['spec_sha256'] == sha256((dest / 'src/port.json').read_bytes()).hexdigest(),
            'wrong browser source identity',
        )
        cmd = [
            ROOT / 'aid',
            'cases',
            'src/port.aid',
            '--proc',
            'operate',
            '--against',
            peer,
            '--model',
            'src/port.json',
            '--from-session',
            path,
            '--rust',
            '--watch',
            'law=inventory',
            '--enabled-only',
            '--where',
            'inventory',
            '--where',
            'fifo',
        ]
        result = reports / f'cases-session-{mode}.json'
        execute(dest, *cmd, '-o', result, expected=1, capture=True)
        r = parse(result.read_bytes())
        replay = parse(execute(dest, *cmd, '--replay', result, expected=1, capture=True))
        require(replay.pop('reproduced') and same(r, replay), 'different CLI replay')
        require(
            r['status'] == 'difference'
            and r['session']['history_verified']
            and r['session']['steps'] == n
            and r['checked'] == r['session']['first_split'] == first
            and r['original']['prefix']['same_states']
            and r['reduced']['prefix']['same_states'],
            'mismatched divergence',
        )
        print(
            'PASS canonical',
            mode,
            n,
            'matched archived commands and frames, first difference',
            first,
            flush=True,
        )
    require(not (dest / 'tools/replay.py').exists(), 'unused custom replayer')
    print('PASS browser controls and exact CLI replay without the private Python adapter', flush=True)


def check(source, dest):
    files = read_case(source)
    _, code, _ = variants(files)
    model, commands = stage(source, dest, files, code)
    build(dest)
    replay_rows(dest, files, model)
    bind_page(dest, commands)
    check_sessions(dest, files)
    require(read_case(source) == files, 'external case changed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument(
        '--out', type=Path, required=True, help='new private destination outside the supplied tree'
    )
    args = parser.parse_args()
    with Session():
        check(args.source, args.out.absolute())
