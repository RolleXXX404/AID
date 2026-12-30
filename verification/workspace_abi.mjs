import {strict as assert} from 'node:assert'
import {readFileSync} from 'node:fs'
import {abi, instantiate} from './module.mjs'

const memory=new WebAssembly.Memory({initial:2,maximum:2})
const api=instantiate(new WebAssembly.Module(readFileSync('module.wasm')),memory)
const view=new DataView(memory.buffer)
const group=abi.workspaces.find(w=>w.name==='Work')
const entry=abi.exports.find(f=>f.name==='advance')
assert.equal(entry.parameters.length,3)
assert.equal(entry.arguments[1].bytes,416)
assert.equal(group.alignment,8)
assert.deepEqual(group.fields.map(f=>f.offset),[0,72,96,352])
assert.deepEqual(group.fields.map(f=>f.access),['loan','loan','edit','edit'])
const ptr=memory.buffer.byteLength-group.bytes, state=64
view.setUint32(state,999,true)
for(let i=0;i<17;i++) view.setUint32(ptr+4*i,i,true)
view.setBigUint64(ptr+72,123456789012345n,true)
view.setBigUint64(ptr+80,0xffffffffffffffffn,true)
const snapshot=()=>Buffer.from(new Uint8Array(memory.buffer))
const start=snapshot()
assert.equal(api.advance(state,ptr,8),2)
assert.equal(Buffer.compare(start,snapshot()),0)
assert.equal(api.advance(state,ptr,5),0)
assert.equal(view.getUint32(state,true),1000)
assert.equal(view.getBigUint64(state+8,true),123456789012345n)
for(let i=0;i<16;i++){
    assert.equal(view.getUint32(ptr+96+16*i,true),i)
    assert.equal(view.getBigUint64(ptr+104+16*i,true),0xffffffffffffffffn)
    assert.equal(view.getUint32(ptr+352+4*i,true),i+6)
}
assert.equal(view.getUint32(memory.buffer.byteLength-4,true),21)
const last=snapshot()
assert.equal(api.advance(state,ptr,0),1)
assert.equal(Buffer.compare(last,snapshot()),0)
