import {strict as assert} from 'node:assert'
import {readFileSync} from 'node:fs'
import {abi, instantiate} from './module.mjs'

const memory = new WebAssembly.Memory({initial:3, maximum:3})
const api = instantiate(new WebAssembly.Module(readFileSync('module.wasm')), memory)
const data = new DataView(memory.buffer)
const pixels = abi.exports.find(f => f.name === 'replace_then_read').arguments[0]
const spectrum = abi.exports.find(f => f.name === 'fetch_bin').arguments[0]
assert.equal(pixels.count, 36864)
assert.equal(pixels.bytes, 147456)
assert.equal(spectrum.count, 512)
assert.equal(spectrum.writable, false)
const last = memory.buffer.byteLength
const image = last - pixels.bytes
assert.equal(api.replace_then_read(image, 36863n, 123, 36863n), 123)
assert.equal(data.getUint32(last - 4, true), 123)
for (const index of [36864n, 0x100000000n, 0xffffffffffffffffn]) {
    assert.equal(api.replace_then_read(image, index, 321, 36863n), 0)
    assert.equal(data.getUint32(last - 4, true), 123)
}
const cell = abi.records.find(r => r.name === 'Complex')
const [re, im] = cell.fields
const view = cell.bytes === 8 ? 'Float32' : 'Float64'
const start = last - spectrum.bytes
assert.equal(spectrum.bytes, cell.bytes * 512)
for (let i=0; i<512; ++i) {
    data['set'+view](start + i * cell.bytes + re.offset, i, true)
    data['set'+view](start + i * cell.bytes + im.offset, -i, true)
}
for (const i of [63,64,447,448,511]) {
    assert.equal(api.fetch_bin(start,i,0), 0)
    assert.equal(data['get'+view](re.offset,true), i)
    assert.equal(data['get'+view](im.offset,true), -i)
}
assert.equal(api.fetch_bin(start,-1,0), 1)
assert.equal(data['get'+view](re.offset,true), 511)
assert.equal(data['get'+view](im.offset,true), -511)
console.log('PASS exact end of Wasm memory, 36864 pixels and 512 complex coefficients')
