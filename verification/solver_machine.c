/* A ray with weight zero copies its left sample without interpolation.
 * For a single horizontal view of 192 ones, every gradient entry is 1.
 * Thus q is 192 in the first 192 bins, alpha = 1/192 and r_next = 0. */
#include "numbers.h"

enum {M=192*192, CAP=256*512};
static _Alignas(64) Aid_SolverWork w, previous;
static _Alignas(64) Aid_SolverState state, before;
static _Alignas(64) Real image[M+2], saved[M+2];

static void copy(void *dst, const void *src, unsigned n) {
    unsigned char *p=dst;
    const unsigned char *q=src;
    for(unsigned i=0;i<n;++i) p[i]=q[i];
}
static int same(const void *x,const void *y,unsigned n) {
    const unsigned char *a=x, *b=y;
    for(unsigned i=0;i<n;++i) if(a[i]!=b[i]) return 0;
    return 1;
}
static void snapshot(void) {
    copy(&before,&state,sizeof state);
    copy(saved,image,sizeof image);
    copy(&previous,&w,sizeof w);
}
static int preserved(int all) {
    if(!same(&state,&before,sizeof state) || !same(image,saved,sizeof image)) return 0;
    if(all) return same(&previous,&w,sizeof w);
    return same(w.p,previous.p,sizeof w.p) && same(w.r,previous.r,sizeof w.r)
        && same(w.rays,previous.rays,sizeof w.rays);
}

static int refuse(Aid_SolverCode expected,int all) {
    snapshot();
    return advance(&state,image+1,&w)==expected && preserved(all);
}

static int start(unsigned vertical) {
    for(unsigned j=0;j<192;++j) {
        w.rays[j].vertical=vertical; w.rays[j].weight=0; w.rays[j].base=0;
    }
    for(unsigned i=0;i<CAP;++i) w.r[i]=(Real)(i<192?1:i<512?0:77);
    image[0]=-42; image[M+1]=81;
    if(start_solver(&state,image+1,&w,1,1e-16)!=Aid_SolverCode_Ok) return 0;
    if(state.iteration || state.views!=1 || state.gamma!=M || state.initial!=M || state.converged ||
       state.alpha!=0 || state.beta!=0 || state.projected_energy!=0) return 0;
    for(unsigned i=0;i<M;++i)
        if(w.p[i]!=1 || w.g[i]!=1 || image[i+1]!=0) return 0;
    return 1;
}

/* All 256 rows of strips use the same horizontal rays. Check both
 * sides of 65536, the very last active element, and recovery after a
 * late numerical error has populated most of the scratch workspace. */
static int full_capacity(void) {
    const unsigned height=256, active=height*192;
    for(unsigned i=0;i<active;++i) {
        w.rays[i].vertical=0; w.rays[i].weight=0; w.rays[i].base=0;
    }
    for(unsigned i=0;i<CAP;++i) w.r[i]=(Real)(i%512<192);
    if(start_solver(&state,image+1,&w,height,0)!=Aid_SolverCode_Ok ||
       state.gamma!=(double)M*height*height || state.converged) return 0;
    w.r[CAP-1]=(Real)__builtin_inf();
    if(!refuse(Aid_SolverCode_NonFinite,0)) return 0;
    w.r[CAP-1]=0;
    if(advance(&state,image+1,&w)!=Aid_SolverCode_Ok || state.iteration!=1 ||
       state.converged!=1 || state.gamma!=0 || state.residual!=0 || state.beta!=0 ||
       state.alpha!=(Real)(1.0/active) || state.projected_energy!=(double)active*active*active)
        return 0;
    for(unsigned i=0;i<M;++i)
        if(image[i+1]!=(Real)(1.0/192) || w.p[i]!=0 || w.g[i]!=0) return 0;
    for(unsigned i=0;i<CAP;++i)
        if(w.r[i]!=0 || w.q[i]!=(i%512<192?(Real)active:0)) return 0;
    return image[0]==-42 && image[M+1]==81 && refuse(Aid_SolverCode_Done,1);
}

int test_abi(void) {
    for(unsigned vertical=0;vertical<2;++vertical) {
        if(!start(vertical)) return __LINE__;
        if(advance(&state,image+1,&w)!=Aid_SolverCode_Ok) return __LINE__;
        if(state.iteration!=1 || state.views!=1 || state.gamma!=0 || state.initial!=M ||
           state.residual!=0 || state.converged!=1 || state.projected_energy!=192*M ||
           state.alpha!=(Real)(1.0/192) || state.beta!=0) return __LINE__;
        if(image[0]!=-42 || image[M+1]!=81) return __LINE__;
        for(unsigned i=0;i<M;++i)
            if(image[i+1]!=(Real)(1.0/192) || w.p[i]!=0 || w.g[i]!=0) return __LINE__;
        for(unsigned i=0;i<512;++i)
            if(w.r[i]!=0 || w.q[i]!=(i<192?192:0)) return __LINE__;
        for(unsigned i=512;i<CAP;++i) if(w.r[i]!=77) return __LINE__;
        if(!refuse(Aid_SolverCode_Done,1)) return __LINE__;
    }

    if(!start(0)) return __LINE__;
    state.converged=2;
    if(!refuse(Aid_SolverCode_State,1)) return __LINE__;
    state.converged=0;
    state.iteration=UINT32_MAX;
    if(!refuse(Aid_SolverCode_State,1)) return __LINE__;
    state.iteration=0; state.views=257;
    if(!refuse(Aid_SolverCode_State,1)) return __LINE__;
    state.views=256; w.rays[49151].base=320;
    if(!refuse(Aid_SolverCode_Geometry,1)) return __LINE__;
    snapshot();
    if(start_solver(&state,image+1,&w,256,1e-16)!=Aid_SolverCode_Geometry || !preserved(1))
        return __LINE__;
    w.rays[49151].base=0;
    state.views=1; state.goal=__builtin_nan("");
    if(!refuse(Aid_SolverCode_State,1)) return __LINE__;
    state.goal=1e-16;

    for(unsigned i=0;i<M;++i) w.p[i]=0;
    if(!refuse(Aid_SolverCode_Alpha,0)) return __LINE__;
    if(!start(0)) return __LINE__;
    state.gamma=0x1p-1022;
    if(!refuse(Aid_SolverCode_Beta,0)) return __LINE__;

    if(!start(1)) return __LINE__;
    w.r[511]=(Real)__builtin_nan("");
    if(!refuse(Aid_SolverCode_NonFinite,0)) return __LINE__;
    if(!start(0)) return __LINE__;
    /* The last estimated pixel overflows the validation gate. Earlier
     * scratch words may be different, the live recurrence must be intact. */
    image[M]=(Real)__builtin_inf();
    if(!refuse(Aid_SolverCode_NonFinite,0)) return __LINE__;
    if(w.planes[0]!=(Real)(1.0/192)) return __LINE__;
    for(unsigned i=0;i<512;++i) w.r[i]=0;
    if(start_solver(&state,image+1,&w,1,0)!=Aid_SolverCode_Ok || !state.converged || state.gamma!=0)
        return __LINE__;
    if(!refuse(Aid_SolverCode_Done,1)) return __LINE__;
    if(!full_capacity()) return __LINE__;
    return 0;
}
#ifndef __wasm32__
int main(void) {return test_abi();}
#endif
