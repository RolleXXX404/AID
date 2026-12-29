'use strict';
const fs = require('node:fs');
const assert = require('node:assert/strict');

const api = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[2]))).exports;
assert.equal(api.test_cases(), 0);
const bytes = api.memory.buffer;
const source = new Uint32Array(bytes, bytes.byteLength - 256, 64);
source.fill(3);
for (const n of [0n, 1n, 3n, 4n, 63n, 64n, 65n, 4294967300n, 0xffffffffffffffffn]) {
    const expected = n > 64n ? 99 : Math.max(Number(n) - 3, 0) * 3;
    assert.equal(api.prefix64(source.byteOffset, n), expected);
}
const dst = new Uint32Array(bytes, bytes.byteLength - 128, 32);
const input = new Uint32Array(bytes, bytes.byteLength - 256, 32);
assert.equal(api.update31(dst.byteOffset, input.byteOffset, 77), 31);
assert.equal(dst[0], 3);
for (let i=1; i<32; ++i) assert.equal(dst[i], (3+i) ^ 77);
