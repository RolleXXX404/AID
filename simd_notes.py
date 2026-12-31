"""Opt-in LLVM 19 vectorization remarks, isolated from the emitting compiler.

LLVM remark filters and the debug stream are process-wide. The helper uses
the same generated IR and the same pass pipeline. Its output has no authority
over the code, SIMD requirements, proof results or the verified loop schedule.
"""

from collections import Counter
import ctypes as C
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryFile

from objectinfo import require

_START = re.compile(
    r'Running pass: (SLPVectorizerPass|LoopVectorizePass) on ([\w.$]+)(?: \(\d+ instructions?\))?'
)
_PRICE = re.compile(r'\bcost (-?\d+)\b(?: (?:and threshold|>=) (-?\d+)\b)?')
_LIMIT = 32


def _worker():
    # The only producer of the payload is the checked build below.
    from aidllvm import _binder, _library, _outputs

    ir, target, opt, simd, kept, no_builtins, wasm_exports, wasm_no_tables = json.load(sys.stdin)
    pattern = b'^(slp-vectorizer|loop-vectorize)$'
    options = [b'aid-vector-remarks'] + [
        b'-pass-remarks' + kind + b'=' + pattern for kind in (b'', b'-missed', b'-analysis')
    ]
    parse = _binder(_library())('ParseCommandLineOptions', None, C.c_int, C.POINTER(C.c_char_p), C.c_char_p)
    argv = (C.c_char_p * (len(options) + 1))(*options, None)
    parse(len(options), argv, b'')
    data = _outputs(ir, target, ('ir', 'asm', 'obj'), opt, False, simd, tuple(kept),
                    trace_passes=True, no_builtins=no_builtins,
                    wasm_exports=tuple(tuple(pair) for pair in wasm_exports), wasm_no_tables=wasm_no_tables)
    json.dump(_digests(data), sys.stdout)


def _digests(products):
    return {key: sha256(products[key]).hexdigest() for key in ('ir', 'asm', 'obj')}


def _entry(name, text, count):
    entry = dict(llvm_pass=name, message=text, count=count)
    match = _PRICE.search(text)
    if match:
        entry['cost'] = int(match[1])
        if match[2] is not None:
            entry['threshold'] = int(match[2])
    return entry


def parse_log(lines, symbols):
    """Only attach a remark while the matching vectorizer pass is active."""
    context = None
    messages = {}
    unmatched = omitted = 0
    for line in lines:
        if line.startswith(('Running pass:', 'Skipping pass:')):
            match = _START.fullmatch(line.rstrip())
            context = match.groups() if match and match[2] in symbols else None
        elif line.startswith('remark: '):
            text = line.removeprefix('remark: ').removeprefix('<unknown>:0:0: ').strip()
            if context is None or not text:
                unmatched += 1
                continue
            name, symbol = context
            counts = messages.setdefault(symbol, Counter())
            key = name, text
            if len(text) > 1024 or (key not in counts and len(counts) >= _LIMIT):
                omitted += 1
                continue
            counts[key] += 1
    rows = {s: [_entry(k, t, count) for (k, t), count in items.items()] for s, items in messages.items()}
    return dict(functions=rows, unattributed=unmatched, omitted=omitted)


def collect(ir, target, opt, simd, kept, products, symbols, *, no_builtins=False,
            wasm_exports=(), wasm_no_tables=False):
    # Collect stderr in a private file. The pass-manager log may be much
    # larger than the module, so only retain selected, deduplicated remarks.
    bootstrap = 'import sys; sys.path.insert(0,sys.argv[1]); from simd_notes import _worker; _worker()'
    args = [sys.executable, '-I', '-S', '-B', '-c', bootstrap, Path(__file__).resolve().parent]
    payload = json.dumps([ir, target, opt, simd, kept, no_builtins, wasm_exports, wasm_no_tables]).encode('ascii')
    with TemporaryFile('w+', encoding='utf-8', errors='replace') as log:
        try:
            proc = subprocess.run(args, input=payload, stdout=subprocess.PIPE, stderr=log, timeout=120)
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError('LLVM vectorization diagnostics timed out') from exc
        require(proc.returncode == 0, 'LLVM vectorization diagnostic replay failed')
        require(
            json.loads(proc.stdout) == _digests(products), 'LLVM diagnostic replay changed compiler output'
        )
        log.seek(0)
        return dict(matched=['target.ll', 'module.s', 'module.o'], **parse_log(log, symbols))


def describe(row, opt):
    """Report one actual message. Only the machine audit decides SIMD status."""
    if row['protected'] or row['kept_scalar']:
        return (
            'vectorization excluded by protocol protection'
            if row['protected']
            else 'explicitly kept scalar'
        )
    if row['status'] == 'eliminated':
        return 'no separate object code'
    messages = row['remarks']
    if not messages:
        return (
            'no vectorizers requested at this level'
            if opt < 2
            else 'no attributed LLVM vectorization remark'
        )
    for prefix in ('vectorized loop', 'Vectorized horizontal reduction', 'Stores SLP vectorized'):
        for m in messages:
            if m['message'].startswith(prefix):
                return m['llvm_pass'] + ' — ' + m['message']
    msg = messages[0]
    return msg['llvm_pass'] + ' — ' + msg['message']
