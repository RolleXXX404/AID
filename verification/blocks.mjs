// Pass one checked bundle as the argument. All sizes and field positions come
// from the compiler. This host deliberately supplies one whole memory page.
import {strict as assert} from 'node:assert'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'

const root = resolve(process.argv[2])
const {abi, instantiate} = await import(pathToFileURL(resolve(root, 'module.mjs')))
const code = new WebAssembly.Module(readFileSync(resolve(root, 'module.wasm')))
const memory = new WebAssembly.Memory({initial:1})
const api = instantiate(code, memory)
const view = new DataView(memory.buffer)
const record = name => abi.records.find(r => r.name === name)
const row = record('Cell')
const sums = record('Totals')
const [src, dst] = abi.exports.find(f => f.name === 'integrate').arguments
assert.equal(src.element,row.name)
assert.equal(src.bytes,src.count*row.bytes)
assert.equal(src.writable,false)
assert.equal(dst.bytes,sums.bytes)
assert.equal(dst.writable,true)
const base = row.alignment
const out = Math.ceil((base+src.bytes)/dst.alignment)*dst.alignment
assert(out+dst.bytes <= view.byteLength)

function word(field) {
    if (field.type==='f32') return 'Float32'
    if (field.type==='f64') return 'Float64'
    throw Error('expected floating field')
}
for (let i=0;i<src.count;i++) {
    for (const f of row.fields)
        view['set'+word(f)](base+i*row.bytes+f.offset,i+f.offset,true)
}
assert.equal(api.integrate(base,out),0)
for (const [component,total] of [
    ['rho','mass'],['mx','x'],['my','y'],['energy','heat'],['dye','pigment']
]) {
    const field = sums.fields.find(f => f.name===total)
    const offset = row.fields.find(f => f.name===component).offset
    const want = src.count*offset + src.count*(src.count-1)/2
    assert.equal(view['get'+word(field)](out+field.offset,true),want)
}
console.log('PASS',src.count,'records,',row.bytes,'bytes each,',sums.bytes,'bytes of totals')
