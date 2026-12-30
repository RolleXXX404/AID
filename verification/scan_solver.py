"""Install the solver on a new local copy of the trusted Scan fixture."""

import argparse
from pathlib import Path

from objectinfo import require
from verification.scan_projector import LIB, append, once, prepare as prepare_forward


def prepare(source, dest):
    prepare_forward(source, dest)
    append(dest / 'src/types.aid', LIB / 'solver_types.aid')
    for part in ('adjoint.aid', 'solver_steps.aid', 'solver.aid'):
        append(dest / 'src/scan.aid', LIB / part)
    build = dest / 'build.py'
    build.write_text(
        once(build.read_text(), "filter_spectrum forward'", "filter_spectrum forward start_solver advance'")
    )
    # --require-simd applies to public entries. This kernel has internal
    # linkage. Check its exact operation and lane counts in the IR and the
    # decoded object on each pinned host and guest build.
    checks = dest / 'tests/ir.py'
    anchor = "        row=report['simd']['functions']['forward']"
    checks.write_text(
        once(
            checks.read_text(),
            anchor,
            """        expected_counts={'back_project':5,'norm_image':1,'norm_strips':2,
            'commit_image':1,'commit_residual':2,'trial_image':1,'trial_residual':2}
        for key,count in expected_counts.items():
            assert edges['raw']['aid.fn.'+key]==count,(key,edges)
        assert edges['target']['advance']>0
        kernel=report['simd']['functions']['aid.fn.back_project']
        lanes='<4 x float>' if p.endswith('f32') else '<2 x double>'
        for op in ('fmul','fadd'):
            key=op+' '+lanes
            assert kernel['ir_fp'].get(key,0)>0 and kernel['packed_fp'].get(key,0)>0,(key,kernel)
        print(p,'advance backedges',edges['target']['advance'],'back_project',kernel['packed_fp'],flush=True)
""" + anchor,
        )
    )
    engine = dest / 'web/engine.mjs'
    code = once(engine.read_text(), 'const rec=(name,n=1)=>', 'const rec=(name,n=1,address)=>')
    code = once(
        code,
        'const ptr=alloc(layout.bytes*n,layout.alignment);',
        'const ptr=address??alloc(layout.bytes*n,layout.alignment);',
    )
    code = once(
        code,
        "this.rays=rec('Ray',N*256);",
        """this.solver=rec('SolverState');
    const workspace=this.abi.workspaces.find(w=>w.name==='SolverWork');
    this.work=alloc(workspace.bytes,Math.max(64,workspace.alignment));
    const part=k=>workspace.fields.find(f=>f.name===k);
    const segment=k=>new T(buf,this.work+part(k).offset,part(k).count);
    this.rays=rec('Ray',N*256,this.work+part('rays').offset);""",
    )
    start = code.index('    this.ref=vec(SIZE);')
    end = code.index('    this.rev=new Uint16Array', start)
    require('this.planes=vec(2*SIZE)' in code[start:end], 'missing separate orientation planes')
    code = (
        code[:start]
        + """    this.ref=vec(SIZE);this.x=vec(SIZE);this.b=vec(LIMIT);
    this.g=segment('g');this.p=segment('p');this.r=segment('r');this.q=segment('q');
    this.tmp=segment('candidate');this.planes=segment('planes');this.t=this.planes.subarray(0,SIZE);
"""
        + code[end:]
    )
    code = once(code, '  advance(){', '  legacyAdvance(){')
    code = once(
        code,
        '  begin(){',
        """  syncSolver(){
    const a=this.solver, d=this.dv;
    this.gamma=d.getFloat64(a.gamma,true);
    this.startGamma=d.getFloat64(a.initial,true);
    this.iter=d.getUint32(a.iteration,true);
    this.done=d.getUint32(a.converged,true)===1;
  }
  begin(){
    this.r.set(this.b.subarray(0,this.len));
    check(this.api.start_solver(this.solver.ptr,this.x.byteOffset,this.work,this.n,this.B===4?1e-16:1e-26),'CGLS start');
    this.history=[];this.syncSolver();
    return this.measure();
  }
  advance(){
    const status=this.api.advance(this.solver.ptr,this.x.byteOffset,this.work);
    if(status===1)return false;
    check(status,'CGLS step');
    this.syncSolver();
    return true;
  }
  legacyBegin(){""",
    )
    # Keep the older JS schedules available for paired measurements only.
    # Neither the production host nor the embedded page needs those paths.
    tests = dest / 'tests'
    (tests / 'paired-engine.mjs').write_text(code)
    (tests / 'paired.mjs').write_text(
        once((tests / 'host.mjs').read_text(), '../web/engine.mjs', './paired-engine.mjs')
    )
    for left, right in (
        ('  legacyForward(', '  adjoint('),
        ('  div(a,b)', '  prepare('),
        ('  legacyBegin(', '  measure('),
    ):
        start = code.index(left)
        end = code.index(right, start)
        code = code[:start] + code[end:]
    # The supplied numerical tests still call ratio directly with the
    # original Step record to verify failure without writes.
    engine.write_text(code)

    host = dest / 'native/reconstruct.c'
    code = once(
        host.read_text(),
        'static Aid_Ray rays[K*N];',
        """static Aid_SolverWork work;
static Aid_SolverState solution;
static Aid_Ray *const rays=work.rays;""",
    )
    code = once(code, 'static Aid_Shift shifts[K][N];\n', '')
    start = code.index('        for(unsigned j=0;j<N;j++)\n            require(!locate(')
    end = code.index('\n    }', start)
    require('rays[i*N+j]=' in code[start:end], 'missing geometry projection')
    code = (
        code[:start]
        + """        for(unsigned j=0;j<N;j++){
            Aid_Shift shift={0};
            require(!locate(j,frame[i].slope,&shift),"Invalid shift");
            rays[i*N+j]=(Aid_Ray){.base=shift.base,.weight=shift.weight,.vertical=frame[i].vertical};
        }"""
        + code[end:]
    )
    code = once(code, 'Aid_Shift w=shifts[i][j];', 'Aid_Ray w=rays[i*N+j];')
    code = once(code, 'frame[i].vertical?tr:pixels', 'w.vertical?tr:pixels')
    require('shifts[' not in code, 'outstanding row scratch')
    start = code.index('static Real image[M]')
    end = code.index('\n', start)
    require('tr[2*M]' in code[start:end], 'missing projector planes')
    code = (
        code[:start]
        + """static Real image[M], b[K*D];
static Real *const tr=work.planes, *const q=work.q, *const tmp=work.candidate;"""
        + code[end:]
    )
    start = code.index('static double divide(')
    end = code.index('static void fft(', start)
    require('static void solve(' in code[start:end], 'missing CGLS host')
    code = (
        code[:start]
        + """static void solve(unsigned steps) {
    memcpy(work.r,b,meta.samples*sizeof(Real));
    require(start_solver(&solution,image,&work,meta.views,sizeof(Real)==4?1e-16:1e-26)==Aid_SolverCode_Ok,"Start");
    for(unsigned i=0;i<steps;i++){
        Aid_SolverCode rc=advance(&solution,image,&work);
        if(rc==Aid_SolverCode_Done)break;
        require(rc==Aid_SolverCode_Ok,"CGLS");
    }
}
"""
        + code[end:]
    )
    host.write_text(code)
    print(
        'PASS selected start_solver and a single advance(state, image, work) on both local hosts',
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('dest', type=Path)
    args = parser.parse_args()
    prepare(args.source, args.dest)


if __name__ == '__main__':
    main()
