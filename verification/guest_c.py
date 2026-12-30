"""C11/Wasm32 client on a self-contained fixed-layout record, without external projects."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from abi_peer import compare
from aidllvm import emit
from check import compile_source
from objectinfo import require
from verification.frontend import checked_ir

SOURCE = """record Row layout(size=16,align=8) { tick:u64 at 0; flags:u32 at 8; }
proc stamp(dst:edit Row, src:loan view<u64,2>, n:u32)->u32 uses[read(src),write(dst)]{
    guard n<2 else return 1;
    dst.tick=src[n]; dst.flags=n;
    return 0;
}"""
CLIENT = """#include "declarations.h"
static Aid_Row row;
static const uint64_t ticks[2] = {UINT64_MAX, UINT64_C(0x8877665544332211)};
int check(void) {
    if (stamp(&row,ticks,1) || row.tick!=ticks[1] || row.flags!=1) return 1;
    if (stamp(&row,ticks,2)!=1 || row.tick!=ticks[1] || row.flags!=1) return 2;
    if (stamp(&row,ticks,0) || row.tick!=ticks[0] || row.flags!=0) return 3;
    return 0;
}
"""
NODE = """const m = new WebAssembly.Module(require('fs').readFileSync('guest.wasm'));
if(WebAssembly.Module.imports(m).length) throw Error('unexpected guest imports');
if(new WebAssembly.Instance(m).exports.check()!==0) throw Error('wrong guest ABI');"""


def guest_c(cc, rust):
    m = compile_source(SOURCE, 'wasm32')
    ir = checked_ir(SOURCE, m, rust)
    with TemporaryDirectory() as work:
        root = Path(work)

        def run(*cmd, expect=None):
            p = subprocess.run(cmd, cwd=root, capture_output=True, timeout=60)
            if expect:
                require(p.returncode and expect in p.stderr, 'missing negative C target diagnostic')
            else:
                require(p.returncode == 0, f'{cmd[0]} returned {p.returncode}: {p.stderr[:320]!r}')

        for target in ('aarch64', 'riscv64', 'x86_64'):
            compare(m, interface(compile_source(SOURCE, target)))
        path = root / 'declarations.h'
        path.write_text(interface(m, 'target-c'), encoding='ascii')
        (root / 'caller.c').write_text(CLIENT, encoding='ascii')
        flags = ['-ffreestanding', '-std=c11', '-Wall', '-Werror', '-c', 'caller.c', '-o', 'caller.o']
        run(cc, '--target=aarch64-linux-gnu', *flags, expect=b'AID guest declarations')
        run(cc, '--target=wasm32', *flags)
        for level in (0, 2):
            (root / 'aid.o').write_bytes(emit(ir, 'wasm32', 'obj', level))
            run('wasm-ld', '--no-entry', '--export=check', 'caller.o', 'aid.o', '-o', 'guest.wasm')
            run('node', '-e', NODE)
        path.write_text(interface(compile_source(SOURCE), 'c'), encoding='ascii')
        run(cc, '--target=wasm32', *flags, expect=b'AID requires 64-bit pointers')
    print(
        'PASS Wasm32 C11 declarations, three native peers, wrong-target controls, O0/O2 guest', flush=True
    )
