'use strict';
const fs = require('node:fs');
const assert = require('node:assert/strict');

for (const bits of [32, 64]) {
    const file = 'view' + bits;
    const moduleObj = new WebAssembly.Module(fs.readFileSync(file + '.wasm'));
    assert.equal(WebAssembly.Module.imports(moduleObj).length, 0);
    const instance = new WebAssembly.Instance(moduleObj);
    const { memory, __heap_base } = instance.exports;
    memory.grow(1);
    const offset = Math.ceil(__heap_base.value / 8) * 8;
    const type = bits === 32 ? Uint32Array : BigUint64Array;
    const word = bits === 32 ? Number : BigInt;
    const bytes = bits / 8;
    const row = new type(memory.buffer, offset, 512);
    const out = new type(memory.buffer, offset + 512 * bytes, 64);
    const binding = require('./' + file + '.cjs')(instance)['from_surface' + bits];
    const dst = {offset:out.byteOffset, words:64};

    for (let pitch = 11; pitch <= 42; ++pitch) {
        const words = 9 * pitch + 11;
        const frame = {offset, words, width:11, height:10, pitch, x:3, y:2};
        for (let i=0; i<words; ++i) row[i] = word(101 + i);
        const expected = [...Array(64).keys()].map(i=>row[(2 + i%8)*pitch+3+Math.floor(i/8)]);
        assert.equal(binding(frame, dst), 0);
        assert.deepEqual([...out], expected);
        const grid = binding.grid({...frame, x:0, y:0}, dst);
        assert.equal(grid(3, 2), 0);
        assert.deepEqual([...out], expected);
        const saved = [...row];
        for (const change of [{words:words-1},{width:7},{height:7},{pitch:10},{x:4},{y:3},
                              {pitch:0xffffffff},{offset:offset+1}]) {
            assert.throws(()=>binding({...frame,...change},dst),RangeError);
        }
        for (const change of [{words:63},{offset},{offset:offset+bytes*(words-1)}]) {
            assert.throws(()=>binding(frame,{...dst,...change}),RangeError);
        }
        assert.throws(()=>grid(3,3),RangeError);
        assert.deepEqual([...row],saved);
        assert.deepEqual([...out],expected);
    }
}
