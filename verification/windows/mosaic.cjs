'use strict';
// Pair a flat Wasm module fed by 16 row copies with a checked read-only window.
// Both input surfaces are already resident before the timed scan.
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const W=2048, H=2048;
function moduleAt(name) {
    const m=new WebAssembly.Module(fs.readFileSync(name));
    assert.deepEqual(WebAssembly.Module.imports(m),[]);
    return new WebAssembly.Instance(m,{});
}
const linked=moduleAt('module.wasm');
const checked=require(path.resolve('binding.cjs'))(linked);
const flat=moduleAt('flat.wasm').exports;
const {memory,__heap_base}=linked.exports;
const start=__heap_base.value;
const pitchA=2064, pitchB=2061;
function surface(offset,pitch) {
    return {offset,words:(H-1)*pitch+W,width:W,height:H,pitch,x:0,y:0};
}
const a=surface(start,pitchA);
const b=surface(a.offset+4*a.words,pitchB);
const out={offset:b.offset+4*b.words,words:4};
memory.grow(Math.ceil((out.offset+16-memory.buffer.byteLength)/65536));
const left=new Uint32Array(memory.buffer,a.offset,a.words);
const right=new Uint32Array(memory.buffer,b.offset,b.words);
const data=new Uint32Array(memory.buffer,out.offset,4);
const base=flat.__heap_base.value;
flat.memory.grow(1);
const sa=new Uint32Array(flat.memory.buffer,base,64);
const sb=new Uint32Array(flat.memory.buffer,base+256,64);
const tmp=new Uint32Array(flat.memory.buffer,base+512,4);
const expected=[];
function fill(step) {
    expected.length=0;
    left.fill(0xaaaa);right.fill(0xbbbb);
    for(let y=0;y<H;y+=8) for(let x=0;x<W;x+=8) {
        const n=expected.length;
        const change=step && (n%step===0);
        const kind=change? [1,4,64][(n/step)%3]:0;
        const seed=Math.imul(n,0x76543211)>>>0;
        let dirty=0;
        for(let i=0;i<64;i++) {
            const row=y+(i>>3),col=x+i%8;
            const prev=(seed^Math.imul(i,0x01000001))>>>0;
            const next=kind===1?seed:kind===4? (seed^((i&1)*0xff00ff00))>>>0:
                kind===64?(prev^0x80000000)>>>0:prev;
            left[row*pitchA+col]=prev;
            right[row*pitchB+col]=next;
            dirty|=prev^next;
        }
        const scratch=[0,0,0,0];
        if(kind===1||kind===4) scratch[0]=seed;
        if(kind===4) {
            scratch[1]=(seed^0xff00ff00)>>>0;
            scratch[2]=scratch[3]=0xaaaaaaaa;
        }
        expected.push([dirty>>>0,kind,...scratch]);
    }
    return expected.filter(t=>t[1]!==0).length;
}

function scan(mode,verify) {
    const windowed=mode!=='gather';
    const fast=mode==='grid';
    a.x=b.x=a.y=b.y=0;
    const diffAt=fast?checked.mos_diff.grid(a,b):null;
    const packAt=fast?checked.mos_pack.grid(b,out):null;
    let count=0,copied=0,checksum=0,n=0;
    const scratch=windowed?data:tmp;
    for(let y=0;y<H;y+=8) for(let x=0;x<W;x+=8,++n) {
        let d;
        if(fast) {
            d=diffAt(x,y);
        } else if(windowed) {
            a.x=b.x=x; a.y=b.y=y;
            d=checked.mos_diff(a,b);
        } else {
            for(let k=0;k<8;k++) {
                const pa=(y+k)*pitchA+x,pb=(y+k)*pitchB+x;
                sa.set(left.subarray(pa,pa+8),k*8);
                sb.set(right.subarray(pb,pb+8),k*8);
                copied+=64;
            }
            d=flat.mos_diff(sa.byteOffset,sb.byteOffset)>>>0;
        }
        if(verify) scratch.fill(0);
        let r=0;
        if(d!==0) {
            ++count;
            r=fast?packAt(x,y):windowed?checked.mos_pack(b,out):flat.mos_pack(sb.byteOffset,tmp.byteOffset);
            checksum=(checksum+d+r)>>>0;
            if(r!==64) checksum=(checksum+scratch[0])>>>0;
            if(r===4) checksum=(checksum+scratch[1]+scratch[2]+scratch[3])>>>0;
        }
        if(verify) assert.deepEqual([d,r,...scratch],expected[n]);
    }
    return {count,checksum,copied};
}
const traffic={};
for(const step of [0,64]) {
    const changed=fill(step);
    const modes=['gather','window','grid'];
    const task=traffic[step]={changed};
    for(const mode of modes) {
        const sample=scan(mode,true);
        assert.equal(sample.count,changed);
        assert.equal(sample.copied,mode==='gather'?W*H*8:0);
        task[mode]={copied_bytes:sample.copied,raw_ns:[]};
        scan(mode,false);
    }
    for(let i=0;i<24;i++) {
        const sums=[];
        for(let pos=0;pos<3;pos++) {
            const mode=modes[(i+(i%2?pos:2-pos))%3];
            const row=task[mode];
            const before=process.hrtime.bigint();
            const r=scan(mode,false);
            const ns=Number(process.hrtime.bigint()-before);
            assert.equal(r.count,changed);
            assert.equal(r.copied,row.copied_bytes);
            row.raw_ns.push(ns);
            sums.push(r.checksum);
        }
        assert.equal(sums[0],sums[1]);
        assert.equal(sums[0],sums[2]);
    }
}
process.stdout.write(JSON.stringify({width:W,height:H,pitchA,pitchB,tiles:expected.length,traffic}));
