// Compare the active numerical state after every step. Only invoke with
// a trusted, locally prepared Scan working directory and matching bundles.
import {strict as assert} from 'node:assert'
import {writeFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'

const root=resolve(process.argv[2]), precision=process.argv[3]
assert(['f32','f64'].includes(precision))
const {host}=await import(pathToFileURL(resolve(root,'tests/paired.mjs')))
const {phantom}=await import(pathToFileURL(resolve(root,'web/engine.mjs')))
const scan=await host(precision), reference=await host(precision)
const goal=precision==='f32'?1e-16:1e-26
const cast=precision==='f32'?Math.fround:x=>x
const image=phantom()
const bytes=v=>Buffer.from(v.buffer,v.byteOffset,v.byteLength)
const equal=(x,y,label)=>assert.equal(Buffer.compare(bytes(x),bytes(y)),0,label)
const entry=scan.abi.exports.find(e=>e.name==='advance')
const layout=scan.abi.workspaces.find(w=>w.name==='SolverWork')
const state=scan.solver
const memory=scan.memory.buffer
const stateBytes=Buffer.from(memory,state.ptr,state.size)
const workBytes=Buffer.from(memory,scan.work,layout.bytes)
const planBytes=()=>Buffer.from(memory,scan.rays.ptr,scan.rays.size*scan.n*192)
const numeric=k=>scan.real(state[k])
const double=k=>scan.dv.getFloat64(state[k],true)
assert.equal(entry.parameters.length,3)
assert.equal(entry.arguments[2].bytes,layout.bytes)
assert.equal(layout.bytes,precision==='f32'?2752512:5111808)
const actualForward=scan.forward
const api=scan.api
reference.forward=reference.legacyForward
let steps=0
function checkState(n) {
    for(const key of ['x','p','g','r']) equal(scan[key],reference[key],key+' at '+n)
    for(const key of ['iter','gamma','done','startGamma']) assert.equal(scan[key],reference[key],key)
    assert.equal(double('residual'),Math.sqrt(reference.energy(reference.r,reference.len)))
}
const checkedViews=[1,3,95,96,128,129,255,256]
const stopAt=[]
for(const n of checkedViews){
    for(const s of [scan,reference]){
        s.r.fill(-7)
        s.acquire(image,n,180)
    }
    const original=Buffer.from(planBytes())
    scan.begin();reference.legacyBegin()
    checkState(n)
    for(let i=0;i<5;++i){
        const gamma=reference.gamma
        const a=reference.legacyAdvance()
        const b=scan.advance()
        assert.equal(a,b)
        checkState(n)
        assert(original.equals(planBytes()))
        if(!a)break
        ++steps
        equal(scan.q.subarray(0,scan.len),reference.q.subarray(0,reference.len),'q')
        const energy=reference.energy(reference.q,reference.len)
        assert.equal(double('projected_energy'),energy)
        assert.equal(numeric('alpha'),cast(gamma/energy))
        assert.equal(numeric('beta'),cast(reference.gamma/gamma))
    }
    stopAt.push(scan.iter)
}
// Set up the third iteration once. Restore identical entry bytes outside
// each timer, with the same generated functions and the same memory.
scan.acquire(image,96,180)
scan.begin()
assert(scan.advance() && scan.advance())
assert.equal(scan.iter,2)
const saved={state:Buffer.from(stateBytes),work:Buffer.from(workBytes),x:Buffer.from(bytes(scan.x))}
const prefix=Buffer.concat([saved.state,saved.x,planBytes(),bytes(scan.p),bytes(scan.r.subarray(0,scan.len))])
const modes=['strips','forward','advance']
function restore(mode){
    saved.state.copy(stateBytes);saved.work.copy(workBytes);saved.x.copy(bytes(scan.x))
    scan.syncSolver()
    scan.forward=mode===0?scan.legacyForward:actualForward
}
const run=[scan.legacyAdvance.bind(scan),scan.legacyAdvance.bind(scan),scan.advance.bind(scan)]
function outputs(){
    return Buffer.concat([bytes(scan.x),bytes(scan.p),bytes(scan.g),
        bytes(scan.r.subarray(0,scan.len)),bytes(scan.q.subarray(0,scan.len))])
}
const calls=[]
let expected,expectedGamma
for(let mode=0;mode<3;++mode){
    restore(mode)
    let count=0
    scan.api=Object.fromEntries(Object.entries(api).map(([name,fn])=>[name,(...args)=>{++count;return fn(...args)}]))
    assert(run[mode]())
    scan.api=api
    calls.push(count)
    expected??=outputs();expectedGamma??=scan.gamma
    assert(expected.equals(outputs()))
    assert.equal(scan.gamma,expectedGamma)
}
assert.deepEqual(calls,[225026,114435,1])
// Freeze an independent cross-host input and expected output, including
// the state at both boundaries. This fixture stays in a temporary directory.
writeFileSync(process.argv[4],Buffer.concat([prefix,stateBytes,expected]),{flag:'wx'})
const permutations=[[0,1,2],[1,2,0],[2,0,1],[0,2,1],[2,1,0],[1,0,2]]
const times=modes.map(()=>[])
for(let trial=0;trial<48;++trial) {
    for(const mode of permutations[trial%6]) {
        restore(mode)
        const step=run[mode]
        const start=process.hrtime.bigint()
        const ok=step()
        const us=Number(process.hrtime.bigint()-start)/1000
        if(trial>=8)times[mode].push(us)
        assert(ok && scan.iter===3)
        assert.equal(scan.gamma,expectedGamma)
        assert(expected.equals(outputs()))
    }
}
console.log(JSON.stringify({profile:'node',precision,views:scan.n,iteration:3,checkedViews,steps,stopAt,
    stateBytes:state.size,workBytes:layout.bytes,calls,modes,times}))
