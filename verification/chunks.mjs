import {strict as assert} from 'node:assert'
import {readFileSync} from 'node:fs'
import {abi, instantiate} from './module.mjs'

const memory = new WebAssembly.Memory({initial:6, maximum:6})
const api = instantiate(new WebAssembly.Module(readFileSync('module.wasm')), memory)
const {count,bytes,writable} = abi.exports.find(f => f.name === 'process_image').arguments[0]
assert.equal(count,36864)
assert(writable)
const begin=memory.buffer.byteLength-bytes
const Type=bytes===4*count ? Float32Array : Float64Array
const data=new Type(memory.buffer,begin,count)
const guard=new Uint32Array(memory.buffer,begin-4,1)
guard[0]=0x12345678
for(let i=0;i<count;++i) data[i]=i-4096
data.set([-0,0,Infinity,-Infinity,NaN],62)
const original=data.slice()
assert.equal(api.process_image(begin),0)
for(let i=0;i<count;++i) assert(Object.is(data[i],original[i]*0.5))
assert.equal(guard[0],0x12345678)

const words=new Uint32Array(memory.buffer,memory.buffer.byteLength-4*1536,1536)
for(const stop of [...Array(25).keys(),0xffffffff]) {
    const used=Math.min(stop,24)
    words.fill(0xfeedface)
    assert.equal(api.stamp(words.byteOffset,stop,1535),used)
    let sum=31
    for(let i=0;i<1536;++i) {
        const expected=i<used*64 ? Math.floor(i/64) : 0xfeedface
        assert.equal(words[i],expected)
        sum=Math.imul(sum,33)^expected
    }
    assert.equal(api.checksum(words.byteOffset,31)>>>0,sum>>>0)
}
console.log('PASS 36864 pixels through end of Wasm memory, 26 suffixes and 26 ordered folds')
