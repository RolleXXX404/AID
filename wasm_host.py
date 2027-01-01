"""Build the opt-in AID Wasm host interface from checked definitions.

Only a fresh object from this compilation can reach the linker. The profile
borrows the host's whole memory and reserves no linear addresses of its own.
"""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from objectinfo import _WasmReader, _function_symbols, require, uleb32, wasm_imports


def select(module, requested):
    """External names are public AID names, never internal mangled symbols."""
    require(module.target == 'wasm32', 'Wasm exports require wasm32')
    require(type(requested) in (tuple, list) and requested, 'choose at least one Wasm export')
    available = {module.source_name(symbol): symbol for symbol in module.exports if module.visible(symbol)}
    selected = set()
    for name in requested:
        require(type(name) is str and name in available, f'unknown or non-public Wasm procedure {name!r}')
        require(name not in selected, f'duplicate Wasm export {name!r}')
        selected.add(name)
    return tuple((symbol, name) for name, symbol in available.items() if name in selected)


_PHYSICAL = {
    'bool': 'i32',
    'pointer': 'i32',
    'i32': 'i32',
    'u32': 'i32',
    'i64': 'i64',
    'u64': 'i64',
    'f32': 'f32',
    'f64': 'f64',
}
_TYPES = {0x7F: 'i32', 0x7E: 'i64', 0x7D: 'f32', 0x7C: 'f64', 0x7B: 'v128'}
_MEMORY = dict(
    module='env', name='__linear_memory', kind='memory', minimum_pages=0, maximum_pages=None, shared=False
)


def _values(reader):
    values = []
    for _ in range(reader.uint()):
        t = reader.byte()
        require(t in _TYPES, 'unsupported Wasm value type')
        values.append(_TYPES[t])
    return values


def _types(data):
    reader = _WasmReader(data)
    types = []
    for _ in range(reader.uint()):
        require(reader.byte() == 0x60, 'expected a function type')
        types.append((_values(reader), _values(reader)))
    reader.finish()
    return types


def _linked_names(reader):
    tables = [body for tag, body in reader.sections() if tag == 1]
    require(len(tables) == 1, 'missing or ambiguous function names after linking')
    items = _WasmReader(tables[0])
    names = {}
    for _ in range(items.uint()):
        idx = items.uint()
        require(idx not in names, 'duplicate Wasm function index')
        names[idx] = items.name()
    items.finish()
    require(len(set(names.values())) == len(names), 'duplicate Wasm function name')
    return names


def lookup_tables(products):
    """A strategy hint for a fresh backend result, never an acceptance test.

    AID emits no data globals in this host profile. Only LLVM's private
    switch tables paired with DataCount and Data justify another lowering.
    The selected module still has to pass all ordinary host checks.
    """
    count = sum(
        line.startswith(b'@switch.table.') and b'private unnamed_addr constant [' in line
        for line in products['ir'].splitlines()
    )
    if not count:
        return 0
    data = products['obj']
    require(data[:8] == b'\0asm\1\0\0\0', 'expected a Wasm object')
    tags = [kind for kind, _ in _WasmReader(data[8:]).sections() if kind]
    return count if tags == [1, 2, 3, 7, 12, 10, 11] else 0


def _relocations(reader, code, ordinal):
    """Only direct calls have a place in this zero-reservation profile."""
    require(reader.uint() == ordinal, 'Wasm relocation has a different target')
    count = reader.uint()
    require(count > 0, 'empty Wasm relocation list')
    previous = 0
    for _ in range(count):
        require(reader.byte() == 0, 'Wasm export requires direct function relocations only')
        pos = reader.uint()
        reader.uint()  # The linker resolves and type-checks the symbol.
        require(previous < pos < len(code) and code[pos - 1] == 0x10, 'expected a direct call relocation')
        _, end = uleb32(code, pos)
        require(end == pos + 5, 'expected a padded function index')
        previous = end - 1
    reader.finish()
    return count


def _sections(data, linked):
    require(data[:8] == b'\0asm\1\0\0\0', 'expected a Wasm binary')
    blocks = {}
    names = relocations = code_ordinal = None
    for ordinal, (tag, body) in enumerate(_WasmReader(data[8:]).sections()):
        if not tag:
            item = _WasmReader(body)
            name = item.name()
            if name == 'linking':
                require(not linked and names is None, 'unexpected Wasm symbol metadata')
                names = _function_symbols(item)
            elif name == 'name' and linked:
                require(names is None, 'ambiguous Wasm symbol metadata')
                names = _linked_names(item)
            elif name.startswith('reloc.'):
                require(
                    not linked and name == 'reloc.CODE' and relocations is None,
                    'unexpected or unresolved Wasm relocations',
                )
                relocations = item
            continue
        if tag in (11, 12):
            raise ValueError(
                f'unsupported Wasm host section {tag} (Data or DataCount). '
                'Exports reserve zero bytes of caller memory. Build without --wasm-export '
                'to arrange a separate data area with a linker.'
            )
        require(tag in (1, 2, 3, 7, 10) or (tag == 6 and linked), f'unsupported Wasm host section {tag}')
        require(tag > max(blocks, default=0), 'duplicate or unordered Wasm host sections')
        if tag == 6:
            # LLD can emit its private, unused __stack_pointer initialized to
            # zero. Its input has no stack imports or global relocations.
            require(body == b'\x01\x7f\x01\x41\x00\x0b', 'unexpected Wasm globals')
        if tag == 10:
            code_ordinal = ordinal
        blocks[tag] = body
    require(names and all(t in blocks for t in (1, 2, 3, 7, 10)), 'incomplete Wasm host module')
    calls = _relocations(relocations, blocks[10], code_ordinal) if relocations else 0
    return blocks, names, calls


def validate(data, selected, abi, *, linked=False):
    """Match the actual function indices, signatures and memory to the ABI."""
    blocks, names, calls = _sections(data, linked)
    require(
        wasm_imports(blocks[2]) == [_MEMORY],
        'expected only unshared env.__linear_memory without reserved pages',
    )
    types = _types(blocks[1])
    functions = _WasmReader(blocks[3])
    indices = [functions.uint() for _ in range(functions.uint())]
    functions.finish()
    require(
        all(i < len(types) for i in indices) and set(names) == set(range(len(indices))),
        'invalid Wasm function table',
    )
    code = _WasmReader(blocks[10])
    require(code.uint() == len(indices), 'Wasm function and code counts differ')
    for _ in indices:
        body = code.field()
        require(len(body) >= 2 and body[-1] == 0x0B, 'incomplete Wasm function')
    code.finish()
    planned = {public: symbol for symbol, public in selected}
    declarations = {p['symbol']: p for p in abi['procedures']}
    exports = _WasmReader(blocks[7])
    actual = []
    for _ in range(exports.uint()):
        public = exports.name()
        require(exports.byte() == 0, 'only functions may be exported')
        index = exports.uint()
        require(
            public in planned and index in names and names[index] == planned[public],
            f'unexpected or misbound Wasm export {public!r}',
        )
        symbol = planned.pop(public)
        require(symbol in declarations, f'missing Wasm ABI declaration for {public}')
        proc = declarations[symbol]
        params, returns = types[indices[index]]
        args = proc['arguments']
        require(
            params == [_PHYSICAL.get(a['type']) for a in args]
            and returns == [_PHYSICAL.get(proc['result']['type'])],
            f'Wasm signature disagrees with ABI for {public}',
        )
        actual.append(dict(name=public, symbol=symbol, index=index, parameters=params, result=returns[0]))
    exports.finish()
    require(not planned, 'requested Wasm export missing')
    return actual, calls


def _link(obj):
    linker = shutil.which('wasm-ld') or shutil.which('wasm-ld-19')
    require(linker, 'install wasm-ld to resolve internal calls in this Wasm build')
    try:
        version = subprocess.check_output([linker, '--version'], text=True, timeout=10).strip()
        with TemporaryDirectory(prefix='aid-wasm-') as name:
            folder = Path(name)
            (folder / 'module.o').write_bytes(obj)
            result = subprocess.run(
                [
                    linker,
                    '--no-entry',
                    '--fatal-warnings',
                    '--import-memory=env,__linear_memory',
                    '--stack-first',
                    '-z',
                    'stack-size=0',
                    'module.o',
                    '-o',
                    'module.wasm',
                ],
                cwd=folder,
                capture_output=True,
                timeout=60,
            )
            require(
                result.returncode == 0,
                'Wasm linking failed: ' + result.stderr.decode('utf-8', 'replace')[:500],
            )
            return (folder / 'module.wasm').read_bytes(), version
    except subprocess.SubprocessError as exc:
        raise ValueError(f'Wasm linker failed: {exc}') from exc


def _bindings(report, abi):
    procs = {p['symbol']: p for p in abi['procedures']}
    host = dict(
        format='aid.wasm',
        version=1,
        memory=report['memory'],
        sha256=report['sha256'],
        exports=[],
        records=abi.get('records', []),
        domains=abi.get('domains', []),
        constants=abi.get('constants', []),
        wires=abi.get('wires', []),
    )
    types = ['export interface AidExports {']
    if abi.get('workspaces'):
        host['workspaces'] = abi['workspaces']
    for entry in report['exports']:
        proc = procs[entry['symbol']]
        params = proc['arguments']
        host['exports'].append(
            dict(**entry, arguments=params, returns=proc['result'], effects=proc['effects'])
        )
        def ts_type(t, logical):
            if logical['type'] == 'bool':
                return '0 | 1'
            return 'bigint' if t == 'i64' else 'number'

        arguments = ', '.join(
            f'p{i}: ' + ts_type(t, params[i]) for i, t in enumerate(entry['parameters'])
        )
        result = ts_type(entry['result'], proc['result'])
        types.append(f'  readonly {json.dumps(entry["name"])}: ({arguments}) => {result};')
    payload = json.dumps(host, sort_keys=True, separators=(',', ':'), ensure_ascii=True)
    types.extend(
        [
            '}',
            f'export declare const abi: {payload};',
            'export declare function instantiate(module: WebAssembly.Module, memory: WebAssembly.Memory): AidExports;',
        ]
    )
    script = (
        '// Generated from the selected AID ABI. Pass the matching module.wasm and caller-owned memory.\n'
        f'export const abi = JSON.parse({json.dumps(payload)});\n'
        'export function instantiate(module, memory) {\n'
        '  return new WebAssembly.Instance(module, {env: {__linear_memory: memory}}).exports;\n'
        '}\n'
    )
    return script.encode('ascii'), ('\n'.join(types) + '\n').encode('ascii')


def publish(files, report, selected):
    abi = json.loads(files['abi.json'])
    data = files['module.o']
    exports, calls = validate(data, selected, abi)
    if calls:
        data, version = _link(data)
        exports, _ = validate(data, selected, abi, linked=True)
        report['tools']['wasm-ld'] = version
    meta = dict(
        exports=exports,
        memory={**_MEMORY, 'reserved_bytes': 0},
        sha256=sha256(data).hexdigest(),
        resolved_calls=calls,
    )
    files['module.wasm'] = data
    files['module.mjs'], files['module.d.mts'] = _bindings(meta, abi)
    report['wasm'] = meta
