/* Concrete inputs for each well-typed edited helper. A modular invariant
 * witness alone would not demonstrate observable behavior on actual inputs. */
#include "numbers.h"
#include <stdio.h>

enum {M=192*192, H=65536, CAP=2*H};
static _Alignas(64) Real a[CAP], b[CAP], c[CAP], d[CAP], x[CAP], y[CAP], u[CAP], v[CAP];
static _Alignas(64) Aid_Ray plan[256*192];

static void fill(Real *dst,Real value) {
    for(unsigned i=0;i<CAP;++i) dst[i]=value;
}
#define CHECK(fn,expr) do { if ((expr)!=0) { fprintf(stderr,"%s failed\n",#fn); return __LINE__; } } while(0)
#define DIFFER(tag,index,ref,bad,expected,changed) do { \
    if((ref)!=(expected) || (bad)!=(changed) || (ref)==(bad)) return __LINE__; \
    printf("%s [%u] reference=%.5g mutation=%.5g\n",#tag,(unsigned)(index),(double)(ref),(double)(bad)); \
} while(0)

int main(void) {
    fill(a,4); fill(b,2); fill(c,1); fill(d,99);
    CHECK(trial_residual, trial_residual(a,b,x,129,-0.5));
    CHECK(sign_r, sign_r(a,b,y,129,-0.5));
    DIFFER(sign_r,0,x[0],y[0],3,5);
    CHECK(upper_r, upper_r(a,b,d,129,-0.5));
    DIFFER(upper_r,H,x[H],d[H],3,99);

    CHECK(trial_image, trial_image(a,b,c,x,0.5,0.25));
    CHECK(sign_x, sign_x(a,b,c,y,0.5,0.25));
    DIFFER(sign_x,0,x[0],y[0],5,3);
    CHECK(scale_p, scale_p(a,b,c,y,0.5,0.25));
    DIFFER(scale_p,M,x[M],y[M],1.5,2);
    CHECK(plane_p, plane_p(a,b,c,y,0.5,0.25));
    DIFFER(plane_p,M,x[M],y[M],1.5,5);
    CHECK(commit_image, commit_image(a,b,x));
    CHECK(copy_p, copy_p(u,v,x));
    DIFFER(copy_p,0,b[0],v[0],1.5,5);

    for(unsigned i=0;i<CAP;++i) c[i]=(i<H?2:11);
    fill(x,-7); fill(y,-7);
    CHECK(commit_residual, commit_residual(x,c,129));
    CHECK(read_r, read_r(y,c,129));
    DIFFER(read_r,H,x[H],y[H],11,2);
    fill(y,-7);
    CHECK(write_r, write_r(y,c,129));
    DIFFER(write_r,H,x[H],y[H],11,-7);
    fill(y,-7);
    CHECK(short_r, short_r(y,c,129));
    DIFFER(short_r,H-1,x[H-1],y[H-1],2,-7);

    for(unsigned j=0;j<192;++j) {
        plan[j].vertical=1;
        plan[j].base=2*j%320;
    }
    fill(a,0); a[1]=7; a[2]=9;
    CHECK(back_project, back_project(a,x,plan,1,b));
    CHECK(turn_g, turn_g(a,y,plan,1,c));
    DIFFER(turn_g,1,x[1],y[1],9,7);
    return 0;
}
