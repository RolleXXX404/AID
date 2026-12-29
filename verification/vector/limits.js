// Check the linked Wasm module. Any over-read past the final lane traps.
'use strict';
const fs = require('node:fs');
const assert = require('node:assert/strict');

const moduleBytes = fs.readFileSync(process.argv[2]);
const api = new WebAssembly.Instance(new WebAssembly.Module(moduleBytes)).exports;
assert.equal(api.test_cases(), 0);
const bytes = api.memory.buffer;
for (const end of [false, true]) {
    const ptr = (n) => end ? bytes.byteLength - n : 0;
    let a = new Uint32Array(bytes, ptr(124), 31);
    a.fill(196);
    assert.equal(api.peak31(a.byteOffset), 196 * 2144 + 30);
    const pairs = new Uint32Array(bytes, ptr(100), 25);
    pairs.fill(0xffffffff);
    assert.equal(api.scaled24(pairs.byteOffset), 65535 * 63 * 64);
    const tags = new Uint32Array(bytes, ptr(64), 16);
    tags.fill(0xffffffff);
    assert.equal(api.priority16(tags.byteOffset) >>> 0, 0x80000000 + 65535 * 63);
    let b = new BigUint64Array(bytes, ptr(104), 13);
    b.fill(2n);
    assert.equal(api.floor13(b.byteOffset), 48n);
    let c = new BigUint64Array(bytes, ptr(56), 7);
    c.fill(0xffffffffffffffffn);
    assert.equal(api.bias7(c.byteOffset, 3n), 7);
    assert.equal(c.every(x => x === 2n), true);
    a = new Uint32Array(bytes, ptr(32), 8);
    a.fill(77);
    const dst = new Uint32Array(bytes, 4096, 8);
    assert.equal(api.mix8(dst.byteOffset, a.byteOffset, a.byteOffset, 5), 8);
    assert.equal(dst.every(x => x === (154 ^ 5)), true);
    if (api.aid_pick) {
        const words = new Uint32Array(bytes, ptr(64), 16);
        words.fill(0x00ff0040);
        assert.equal(api.aid_pick(words.byteOffset), 64 * 256 * 16 + 15);
    }
}
