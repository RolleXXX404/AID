// Compare the scalar and full-spectrum entries in the same Wasm instance.
// Run only on a trusted local Scan working copy prepared by scan_filter.py.
import {strict as assert} from 'node:assert'
import {readFileSync, writeFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'

const root=resolve(process.argv[2])
const {host}=await import(pathToFileURL(resolve(root,'tests/host.mjs')))
const precision=process.argv[3]
assert(['f32','f64'].includes(precision))
const scan=await host(precision)
scan.load(Uint8Array.from(readFileSync(resolve(root,'examples/gear.aidscan'))).buffer)
const {n,plan,api,z,tw,cosine,rev,memory}=scan
assert.equal(n,96)
const N=512
const stride=z.size
const bytes=n*N*stride
const shape=scan.abi.exports.find(e=>e.name==='filter_spectrum').arguments
assert.equal(shape[0].count, N)
assert.equal(shape[1].count, N/2+1)
assert.equal(shape[5].bytes, N*stride)
assert.equal(shape[5].writable,true)
const start=Math.ceil((scan.tmp.byteOffset+scan.tmp.byteLength)/64)*64
const pointers=[start+bytes,start+2*bytes]
assert(start+3*bytes<=memory.buffer.byteLength)
const data=new Uint8Array(memory.buffer,start,bytes)
const out=pointers.map(p=>Buffer.from(memory.buffer,p,bytes))
out[0].fill(42)
out[1].fill(99)
const params=new scan.Type(n+2)
const step=params[n]=scan.arc*(Math.PI/180)/n
const taper=params[n+1]=0.32
for(let i=0;i<n;++i) {
    scan.spectrum(scan.b,i*N)
    data.set(new Uint8Array(memory.buffer,z.ptr,N*stride),i*N*stride)
    params[i]=plan[i].gain
}
const original=Buffer.from(data)
const one=(output)=>{
    for(let i=0;i<n;++i) {
        const src=start+i*N*stride, dst=output+i*N*stride
        for(let j=0;j<N;++j) {
            const gain=plan[i].gain
            const status=api.ramp(src+(j&~63)*stride,j,cosine[Math.min(j,N-j)],
                taper,gain,step,dst+rev[j]*stride)
            if(status!==0) throw Error('scalar filter failed')
        }
    }
}
const all=(output)=>{
    for(let i=0;i<n;++i) {
        const status=api.filter_spectrum(start+i*N*stride,tw[1].ptr,
            taper,plan[i].gain,step,output+i*N*stride)
        if(status!==0) throw Error('spectrum filter failed')
    }
}
const repeats=8
const times=[[],[]]
for (let sample=-8; sample<40; ++sample) {
    const first=sample&1
    for (let j=0;j<2;++j) {
        const mode=first^j
        const compute=mode?all:one
        const dst=pointers[mode^((sample>>1)&1)]
        const t=process.hrtime.bigint()
        for(let k=0;k<repeats;++k) compute(dst)
        const elapsed=Number(process.hrtime.bigint()-t)
        if(sample>=0) times[mode].push(elapsed/repeats/1000)
    }
    assert.equal(Buffer.compare(out[0],out[1]),0)
    assert.equal(Buffer.compare(original,data),0)
}
const table=Buffer.from(memory.buffer,tw[1].ptr,(N/2+1)*tw[1].size)
const fixture=Buffer.concat([original,table,Buffer.from(params.buffer),out[0]])
writeFileSync(resolve(root,'build/bench-'+precision+'.bin'),fixture,{flag:'wx'})
console.log(JSON.stringify({profile:'node',precision,views:n,repeats,bytes,times}))
