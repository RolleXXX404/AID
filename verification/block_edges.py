"""Read and update the very last word of a maximal block on the host and in Wasm."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from abi import interface
from aidllvm import emit
from bundle import generate
from postcheck import group_claims
from objectinfo import require
from verification.blocks import checked
from verification.native import native_target

SOURCE = """struct Page layout(size=4096, align=64) { tail:u32 at 4092; }
proc final_word(rows:loan view<Page,64>, n:u64)->u32 uses[read(rows)]
    ensures [n>=64 => result==0, all k in 0..64 { n==k => result==rows[k].tail }] {
    guard n<64 else return 0;
    return rows[n].tail;
}
proc replace_last(rows:edit view<Page,64>, value:u32)->u32 uses[read(rows),write(rows)]
    ensures [result==0, rows[63].tail==value, !unwritten(rows)] {
    rows[63].tail=value;
    return 0;
}
"""
NATIVE = r"""
#define _GNU_SOURCE
#include "page.h"
#include <sys/mman.h>
#include <unistd.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#define CHECK(x) do { if(!(x)) abort(); } while(0)
int main(void) {
    long page=sysconf(_SC_PAGESIZE);
    const size_t size=64*sizeof(Aid_Page);
    CHECK(page>0 && size==262144 && size%(size_t)page==0);
    unsigned char *region=mmap(NULL,size+2*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    CHECK(region!=MAP_FAILED);
    Aid_Page *data=(Aid_Page *)(void *)(region+page);
    CHECK(!mprotect(data,size,PROT_READ|PROT_WRITE));
    for(unsigned i=0;i<64;i++) data[i].tail=111+i;
    unsigned char *copy=malloc(size);
    CHECK(copy);
    memcpy(copy,data,size);
    CHECK(replace_last(data,UINT32_MAX)==0 && data[63].tail==UINT32_MAX);
    CHECK(!memcmp(copy,data,size-4));
    CHECK(replace_last(data,174)==0 && !memcmp(copy,data,size));
    free(copy);
    CHECK(!mprotect(data,size,PROT_READ));
    for(uint64_t i=0;i<64;++i) CHECK(final_word(data,i)==111+i);
    const uint64_t outside[]={64,65,UINT32_MAX,UINT64_C(1)<<32,UINT64_MAX};
    for(unsigned i=0;i<5;++i) CHECK(!final_word(data,outside[i]));
    CHECK(!munmap(region,size+2*page));
    printf("host read-only block between inaccessible pages, page size %ld\n",page);
    return 0;
}
"""
GUEST = r"""
import {abi, instantiate} from './module.mjs'
import {readFileSync} from 'node:fs'
import {strict as assert} from 'node:assert'
const code=new WebAssembly.Module(readFileSync('module.wasm'))
const memory=new WebAssembly.Memory({initial:4,maximum:4})
const api=instantiate(code,memory)
const word=new DataView(memory.buffer)
const {bytes:stride,fields}=abi.records[0]
const block=abi.exports[0].arguments[0]
assert.equal(block.count,64)
assert.equal(block.bytes,memory.buffer.byteLength)
assert.equal(63*stride+fields[0].offset,block.bytes-4)
for(let i=0;i<64;i++) word.setUint32(i*stride+fields[0].offset, 111+i,true)
const saved=new Uint8Array(memory.buffer).slice()
assert(abi.exports.find(e=>e.name==='replace_last').arguments[0].writable)
assert.equal(api.replace_last(0,0xffffffff),0)
assert.equal(word.getUint32(block.bytes-4,true),0xffffffff)
assert.deepEqual(saved.subarray(0,-4),new Uint8Array(memory.buffer,0,block.bytes-4))
assert.equal(api.replace_last(0,174),0)
assert.deepEqual(saved,new Uint8Array(memory.buffer))
for(let i=0;i<64;i++) assert.equal(api.final_word(0,BigInt(i)),111+i)
for(const n of [64n,65n,0xffffffffn,0x100000000n,0xffffffffffffffffn])assert.equal(api.final_word(0,n),0)
"""


def main():
    for target in [native_target(), 'wasm32']:
        m, ir, proofs = checked(SOURCE, target, 'expand')
        require(
            [proof.conditions for proof in proofs] == [65, 3],
            'expected one postcondition for each valid word and one for rejection',
        )
        with TemporaryDirectory() as work:
            folder = Path(work)
            for level in range(4):
                if target == 'wasm32':
                    with group_claims(8):
                        files, _ = generate(
                            m, SOURCE.encode(), level, False, wasm_export=('final_word', 'replace_last')
                        )
                    for file in ('module.mjs', 'module.wasm'):
                        (folder / file).write_bytes(files[file])
                    subprocess.run(
                        ['node', '--input-type=module', '-e', GUEST], cwd=folder, check=True, timeout=30
                    )
                else:
                    (folder / 'page.h').write_text(interface(m, 'c'), encoding='ascii')
                    (folder / 'test.c').write_text(NATIVE, encoding='ascii')
                    (folder / 'page.o').write_bytes(emit(ir, target, 'obj', level))
                    subprocess.run(
                        [
                            'cc',
                            '-std=c11',
                            '-O2',
                            '-Wall',
                            '-Wextra',
                            '-Werror',
                            '-no-pie',
                            'test.c',
                            'page.o',
                            '-o',
                            'test',
                        ],
                        cwd=folder,
                        timeout=60,
                        check=True,
                    )
                    subprocess.run([folder / 'test'], cwd=folder, check=True, timeout=30)
                print(
                    f'PASS {target} O{level} 64 words, 5 out-of-range indices and isolated store at offset 262140',
                    flush=True,
                )


if __name__ == '__main__':
    main()
