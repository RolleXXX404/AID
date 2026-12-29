'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const mod = new WebAssembly.Module(fs.readFileSync('module.wasm'));
assert.deepEqual(WebAssembly.Module.imports(mod), []);
const instance = new WebAssembly.Instance(mod, {});
const {memory,__heap_base} = instance.exports;
const start = __heap_base.value;
memory.grow(1);
const api = require('./binding.cjs')(instance);
const frame = {offset:start,words:128,width:11,height:10,pitch:13,x:3,y:2};
const tile = {offset:start+512,words:64,width:8,height:8,pitch:8,x:0,y:0};
const input = new Uint32Array(memory.buffer,frame.offset,128);
const dst = new Uint32Array(memory.buffer,tile.offset,64);
for (let i=0;i<128;++i) input[i]=0x80000000+i;
assert.equal(api.sample(frame,tile),0);
for (let i=0;i<64;i++)
    assert.equal(dst[i],input[(2+(i>>3))*13+3+i%8]);
assert.equal(input[127],dst[63]);
assert.equal(api.compare(frame,frame),0);
dst[63]^=0x80000000;
assert.equal(api.compare(frame,tile),0x80000000);
const wide = {offset:memory.buffer.byteLength-88,words:11,width:4,height:2,pitch:7,x:0,y:0};
const a = new BigUint64Array(memory.buffer,wide.offset,11);
a[10]=0xffffffffffffffffn;
assert.equal(api.select_word(7n,wide),a[10]);
assert.equal(api.select_word(0x100000007n,wide),0n);
const before = new Uint8Array(memory.buffer).slice();
let checks=0;
function deny(fn, error=RangeError) {
    assert.throws(fn,error);
    assert.deepEqual(new Uint8Array(memory.buffer),before);
    ++checks;
}
for (const bad of [
    {offset:0},{offset:start+1},{offset:0xfffffffc},{words:127},{words:1.5},
    {words:0xffffffff},{width:7},{height:7},{x:4},{y:3},{height:0xffffffff},
    {x:-1},{x:0xffffffff},{y:NaN},{pitch:10},{pitch:0xffffffff},{pitch:1n}
]) deny(()=>api.sample({...frame,...bad},tile));
for (const bad of [{offset:start},{offset:start+508},{words:63},{offset:start+513}])
    deny(()=>api.sample(frame,{...tile,...bad}));
for (const bad of [-1n,1n<<64n,0,3.2,true]) deny(()=>api.select_word(bad,wide));
deny(()=>api.sample(frame),TypeError);
deny(()=>api.select_word(1n,{...wide,offset:wide.offset+8}));
deny(()=>api.select_word(1n,{...wide,offset:wide.offset-4}));
assert.equal(checks,29);
const original={...frame,x:0,y:0};
const call=api.sample.grid(original,tile);
original.pitch=0;
original.offset=tile.offset;
original.width=0xffffffff;
deny(()=>call(4,2));
deny(()=>call(3,3));
deny(()=>call(-1,0));
deny(()=>call(3,NaN));
deny(()=>call(0x100000000,0));
deny(()=>api.sample.grid(frame,tile));
deny(()=>api.sample.grid({...frame,x:0,y:0},{...tile,offset:start+508}));
const compare=api.compare.grid({...frame,x:0,y:0},tile);
deny(()=>compare(1,0));  // Only the first surface has space at x=1.
assert.equal(checks,37);
memory.grow(1);
assert.equal(call(3,2),0);
const last=new Uint32Array(memory.buffer,tile.offset,64);
assert.equal(last[63],0x8000007f);
assert.equal(api.select_word.grid(7n,wide)(0,0),0xffffffffffffffffn);
const examples=fs.readFileSync('geometry.tsv','ascii').trim().split('\n');
assert.equal(examples.length,8400);
for(const line of examples) {
    const [width,height,pitch,words,x,y,valid]=line.split(' ').map(Number);
    const view={offset:start,words,width,height,pitch,x,y};
    if(valid) assert.equal(api.compare(view,view),0);
    else assert.throws(()=>api.compare(view,view),RangeError);
}
