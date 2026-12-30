"""Integrate the verified forward pass into a fresh pinned local Scan copy."""

import argparse
import json
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from objectinfo import require
from verification.frontend import ROOT
from verification.native import native_target
from verification.scan_filter import prepare as prepare_filter, summarize

LIB = ROOT / 'library/tomography'


def once(text, anchor, replacement):
    require(text.count(anchor) == 1, f'expected one occurrence of {anchor[:45]!r}')
    return text.replace(anchor, replacement)


def append(path, source):
    with path.open('a', encoding='utf-8') as stream:
        stream.write('\n' + source.read_text('ascii'))


def prepare(source, dest):
    prepare_filter(source, dest)
    append(dest / 'src/types.aid', LIB / 'geometry.aid')
    append(dest / 'src/scan.aid', LIB / 'forward.aid')
    build = dest / 'build.py'
    text = once(build.read_text(), "back filter_spectrum'", "back filter_spectrum forward'")
    build.write_text(
        once(
            text,
            "*flags,'-o',bundle",
            """'--simd','--no-builtins','--group-claims=8',
                        '--require-simd','forward',*flags,'-o',bundle""",
        )
    )
    ir = dest / 'tests/ir.py'
    text = once(
        ir.read_text(),
        '    raw=subprocess.check_output',
        """    if p!='dispatch':
        args+=['--group-claims=8']
        report=json.loads((folder/'report.json').read_bytes())
        edges=report['loops']['backedges']
        for name,n in [('plan_prefix',1),('turn_image',2),('deposit',1),('project_pass',3)]:
            assert edges['raw']['aid.fn.'+name]==n,name
        assert edges['target']['forward']>0
        row=report['simd']['functions']['forward']
        assert {'fadd','fmul'} <= {k.split()[0] for k in set(row['ir_fp']) & set(row['packed_fp'])}
        print(p,'forward backedges',edges['target']['forward'],row['packed_fp'],flush=True)
    extra=[] if p=='dispatch' else ['--simd']
    raw=subprocess.check_output""",
    )
    ir.write_text(once(text, "rs,'raw',*args", "rs,'raw',*args,*extra"))

    engine = dest / 'web/engine.mjs'
    code = once(
        engine.read_text(),
        "this.shift=rec('Shift');",
        """this.shift=rec('Shift');
    this.rays=rec('Ray',N*256);""",
    )
    code = once(code, 'this.t=vec(SIZE);', 'this.planes=vec(2*SIZE);this.t=this.planes.subarray(0,SIZE);')
    code = once(
        code,
        'weights[row]=w;',
        """weights[row]=w;
        const ray=this.rays, delta=(i*N+row)*ray.size;
        this.setReal(ray.weight+delta,w);
        dv.setUint32(ray.base+delta,base,true);
        dv.setUint32(ray.vertical+delta,vertical,true);""",
    )
    code = once(
        code,
        '  forward(src,dst) {',
        """  forward(src,dst) {
    check(this.api.forward(src.byteOffset,dst.byteOffset,this.rays.ptr,this.n,this.planes.byteOffset),'Forward');
  }
  legacyForward(src,dst) {""",
    )
    engine.write_text(code)

    host = dest / 'native/reconstruct.c'
    code = once(
        host.read_text(),
        'static Aid_Shift shifts[K][N];',
        """static Aid_Shift shifts[K][N];
static Aid_Ray rays[K*N];""",
    )
    code = once(code, 'tr[M],', 'tr[2*M],')
    code = once(code, 'memset(tr,0,sizeof tr);', 'memset(tr,0,M*sizeof(Real));')
    point = 'require(!locate(j,frame[i].slope,&shifts[i][j]),"Invalid shift");'
    code = once(
        code,
        point,
        point
        + """
        for(unsigned j=0;j<N;j++)
            rays[i*N+j]=(Aid_Ray){.base=shifts[i][j].base,.weight=shifts[i][j].weight,.vertical=frame[i].vertical};""",
    )
    point = 'static void apply(Real *pixels,Real *strips,int adjoint) {'
    code = once(
        code,
        point,
        point
        + """
    if(!adjoint){
        require(!forward(pixels,strips,rays,meta.views,tr),"Forward");
        return;
    }""",
    )
    host.write_text(code)
    print('PASS selected the same geometry and one forward entry on both local hosts', flush=True)


def result(reply):
    row = json.loads(reply)
    prep = row['prep']
    require(
        len(prep) == 40 and min(prep) > 0 and row['calls'] == [110592, 1], 'wrong preparation or call count'
    )
    summarize(reply)
    print(
        row['profile'],
        row['precision'],
        'repack median/p95 us',
        f'{median(prep):.3f}/{sorted(prep)[37]:.3f}',
        flush=True,
    )


def benchmark(dest, work):
    dest = dest.resolve()
    require(native_target() in ('aarch64', 'x86_64'), 'expected a Linux C11 host')
    for precision in ('f32', 'f64'):
        temp = work / ('rays-' + precision + '.bin')
        folder = dest / 'build' / ('native-' + precision)
        client = work / ('forward-' + precision)
        reply = subprocess.check_output(
            ['node', Path(__file__).with_suffix('.mjs'), dest, precision, temp], cwd=dest, timeout=180
        )
        result(reply)
        flags = ['-DSINGLE'] if precision == 'f32' else []
        subprocess.run(
            [
                'cc',
                '-std=c11',
                '-O3',
                '-Wall',
                '-Wextra',
                '-Werror',
                '-ffp-contract=off',
                '-fno-fast-math',
                *flags,
                '-I',
                folder,
                Path(__file__).with_suffix('.c'),
                folder / 'module.o',
                '-o',
                client,
            ],
            check=True,
            timeout=60,
        )
        result(subprocess.check_output([client, temp], cwd=dest, timeout=180))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    create = sub.add_parser('prepare', help='create a fresh copy without building it')
    create.add_argument('source', type=Path)
    create.add_argument('dest', type=Path)
    measure = sub.add_parser('bench', help='run the separately built trusted client')
    measure.add_argument('dest', type=Path)
    args = parser.parse_args()
    if args.command == 'prepare':
        prepare(args.source, args.dest)
    else:
        with TemporaryDirectory(prefix='aid-projector-') as tmp:
            benchmark(args.dest, Path(tmp))


if __name__ == '__main__':
    main()
