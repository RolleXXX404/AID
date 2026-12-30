// Read one raw, pinned checkpoint. Derive slot widths from AID's Wasm ABI.
import {strict as assert} from 'node:assert'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'

const root = resolve(process.argv[2])
const {abi, instantiate} = await import(pathToFileURL(resolve(root, 'module.mjs')))
const [row, count, dst] = abi.exports.find(f => f.name === 'integrate').arguments
assert.equal(count.type, 'u32')
assert.equal(row.count, 6)
assert.equal(row.writable, false)
assert.equal(dst.writable, true)
const stride = row.bytes / row.count
const src = readFileSync(0)
assert.equal(src.length, 244 * 124 * stride)
const base = Math.ceil(dst.bytes / row.alignment) * row.alignment
const memory = new WebAssembly.Memory({initial: Math.ceil((base + src.length) / 65536)})
const code = new WebAssembly.Module(readFileSync(resolve(root, 'module.wasm')))
const api = instantiate(code, memory)
const grid = new Uint8Array(memory.buffer, base, src.length)
grid.set(src)
const output = Buffer.from(memory.buffer, 0, dst.bytes)
for (let y = 2; y < 122; ++y) {
    for (let x = 2; x < 242; x += row.count) {
        assert.equal(api.integrate(base + (244 * y + x) * stride, row.count, 0), 0)
    }
}
const saved = Buffer.from(output)
for (const length of [0, 7, 0xffffffff]) {
    assert.equal(api.integrate(base, length, 0), Number(length > row.count))
    assert.deepEqual(output, saved)
}
assert.equal(Buffer.compare(src, grid), 0)
process.stdout.write(saved)
