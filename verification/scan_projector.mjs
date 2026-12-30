// Compare the previous and current forward pass on the same local Wasm instance.
import {strict as assert} from 'node:assert'
import {writeFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'

const root=resolve(process.argv[2]), precision=process.argv[3]
assert(['f32','f64'].includes(precision))
const {host}=await import(pathToFileURL(resolve(root,'tests/host.mjs')))
const {phantom}=await import(pathToFileURL(resolve(root,'web/engine.mjs')))
const scan=await host(precision)
const {api,ref,q,b,planes,rays,dv,B,memory}=scan
const image=phantom(), N=192, D=512
const shape=scan.abi.exports.find(e=>e.name==='forward').arguments
assert.deepEqual(shape.map(p=>p.count),[N*N,D*256,N*256,undefined,2*N*N])
assert.deepEqual(shape.map(p=>p.writable),[false,true,false,undefined,true])
assert.equal(shape[2].bytes,rays.size*N*256)
const bytes=view=>Buffer.from(view.buffer,view.byteOffset,view.byteLength)
const copy=view=>Buffer.from(bytes(view))
const compare=(a,b)=>assert.equal(Buffer.compare(a,b),0)
const call=n=>api.forward(ref.byteOffset,q.byteOffset,rays.ptr,n,planes.byteOffset)
const planBytes=()=>Buffer.from(memory.buffer,rays.ptr,scan.n*N*rays.size)
const inputs=()=>Buffer.concat([bytes(ref),planBytes()])
let accepted=0, rejected=0
for(const n of [1,3,96,255,256]) {
    scan.geometry(n,180)
    ref.set(image)
    const snapshot=inputs()
    q.fill(19);b.fill(19)
    scan.legacyForward(ref,b)
    assert.equal(call(n),0)
    compare(bytes(b),bytes(q)) // Includes the untouched suffix.
    compare(snapshot,inputs())
    for(let i=0;i<N*N;i++) {
        assert.equal(planes[i],ref[i])
        assert.equal(planes[N*N+i],ref[(i%N)*N+Math.floor(i/N)])
    }
    ++accepted
}
// Damage the last row, then the first as well. The earliest refusal must
// report its exact zero-based index and leave both writable regions intact.
const saveQ=copy(q), savePlanes=copy(planes)
function reject(n,status) {
    const readOnly=inputs()
    assert.equal(call(n),status)
    compare(copy(q),saveQ);compare(copy(planes),savePlanes);compare(inputs(),readOnly)
    ++rejected
}
for(const n of [0,257,0xffffffff]) reject(n,1)
for(const i of [0,1,N-1,N,96*N-1,256*N-1]) {
    const k=i*rays.size
    for(const [field,bad] of [['base',320],['base',0xffffffff],['vertical',2],
                               ['weight',-1],['weight',1],['weight',Infinity],['weight',NaN]]) {
        const pos=rays[field]+k
        const write=x=>field==='weight'?scan.setReal(pos,x):dv.setUint32(pos,x,true)
        const good=field==='weight'?scan.real(pos):dv.getUint32(pos,true)
        write(bad)
        reject(256,i+2)
        write(good)
    }
}
const initial=Buffer.from(planBytes())
dv.setUint32(rays.vertical+27*rays.size,4,true)
dv.setUint32(rays.base+13*rays.size,328,true)
reject(256,15)
initial.copy(planBytes())
// A bad, unused row cannot prevent a shorter pass.
dv.setUint32(rays.base+96*N*rays.size,320,true)
assert.equal(call(96),0)
initial.copy(planBytes())

scan.acquire(image,96,180)
const known=copy(b.subarray(0,scan.len)), clean=inputs()
const legacy=scan.legacyForward.bind(scan), grouped=scan.forward.bind(scan)
let calls=[0,0]
scan.api={...api, project(...args){++calls[0];return api.project(...args)},
                  forward(...args){++calls[1];return api.forward(...args)}}
legacy(ref,q)
grouped(ref,b)
scan.api=api
assert.deepEqual(calls,[96*N*6,1])
function pack(){
    for(let v=0;v<scan.n;v++){
        const frame=scan.plan[v]
        for(let i=0;i<N;i++){
            const delta=(v*N+i)*rays.size
            scan.setReal(rays.weight+delta,frame.weights[i])
            dv.setUint32(rays.base+delta,frame.offsets[i]/B-v*D,true)
            dv.setUint32(rays.vertical+delta,frame.vertical,true)
        }
    }
}
const repeats=3,times=[[],[]],prep=[]
for(let sample=-8; sample<40; ++sample) {
    const t=process.hrtime.bigint()
    pack()
    const elapsed=Number(process.hrtime.bigint()-t)/1000
    if(sample>=0) prep.push(elapsed)
    compare(inputs(),clean)
    for(let j=0;j<2;++j) {
        const mode=(sample&1)^j
        const compute=mode?grouped:legacy
        const dst=[b,q][mode^((sample>>1)&1)]
        const start=process.hrtime.bigint()
        for(let k=0;k<repeats;++k) compute(ref,dst)
        const delta=Number(process.hrtime.bigint()-start)
        if(sample>=0) times[mode].push(delta/repeats/1000)
        compare(known,bytes(dst.subarray(0,scan.len)))
        compare(inputs(),clean)
    }
}
writeFileSync(process.argv[4],Buffer.concat([clean,known]),{flag:'wx'})
console.log(JSON.stringify({profile:'node',precision,views:scan.n,repeats,calls,accepted,rejected,
                            bytes:known.length,planBytes:planBytes().length,prep,times}))
