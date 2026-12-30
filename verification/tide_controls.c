/* Concrete Tide controls. Compare two successful, numerically different
 * updates and one late refusal on an explicitly damaged direction vector. */
#include "numbers.h"
#ifdef TIDE_HOST
#include <stdio.h>
#endif

static _Alignas(64) Aid_Live state, expected;
static _Alignas(64) Aid_Trial scratch;
static _Alignas(64) Aid_Slopes slopes;
static _Alignas(64) Aid_Progress s, saved;

static void save_image(void) {
    unsigned char *a=(unsigned char*)&saved, *b=(unsigned char*)&expected;
    for(unsigned i=0;i<sizeof saved;i++) a[i]=((const unsigned char*)&s)[i];
    for(unsigned i=0;i<sizeof expected;i++) b[i]=((const unsigned char*)&state)[i];
}

static int preserved(void) {
    const unsigned char *a=(const unsigned char*)&saved, *b=(const unsigned char*)&expected;
    for(unsigned i=0;i<sizeof saved;i++) if(a[i]!=((const unsigned char*)&s)[i]) return 0;
    for(unsigned i=0;i<sizeof expected;i++) if(b[i]!=((const unsigned char*)&state)[i]) return 0;
    return 1;
}

static int reset(void) {
    slopes.dx[0]=1;
    return begin_solve(&s,&state,&scratch,&slopes)==0 &&
           s.tick==0 && s.gamma==2 && state.dir[0]==-1 && state.dir[1]==1;
}

int test_abi(void) {
    if(!reset() || attempt(&s,&state,&scratch,0)!=0) return __LINE__;
    if(s.tick!=1 || !(s.gamma>0) || !(s.beta>0) || !(state.height[0]<0)) return __LINE__;
    if(state.dir[0]!=scratch.g[0]-s.beta || state.ry[0]==state.rx[0]) return __LINE__;
    save_image();

    if(!reset() || reversed_scale(&s,&state,&scratch,0)!=0) return __LINE__;
    if(s.tick!=1 || s.beta!=saved.beta || state.dir[0]==expected.dir[0] ||
       state.dir[0]!=scratch.g[0]+s.beta) return __LINE__;
#ifdef TIDE_HOST
    printf("wrong-beta-sign status 0, dir[0] reference=%a changed=%a\n",
           (double)expected.dir[0],(double)state.dir[0]);
#endif
    if(!reset() || wrong_plane(&s,&state,&scratch,0)!=0) return __LINE__;
    if(s.tick!=1 || state.ry[0]!=expected.rx[0] || state.ry[0]==expected.ry[0]) return __LINE__;
#ifdef TIDE_HOST
    printf("swap-residual status 0, ry[0] reference=%a changed=%a\n",
           (double)expected.ry[0],(double)state.ry[0]);
#endif

    if(!reset() || attempt(&s,&state,&scratch,0)!=0) return __LINE__;
    /* Fault injection by the caller. The positive saved energy is kept.
     * A zero direction makes the next projected energy exactly zero. */
    for(unsigned i=0;i<16384;i++) state.dir[i]=0;
    save_image();
    if(attempt(&s,&state,&scratch,1)!=8 || !preserved()) return __LINE__;
    if(premature(&s,&state,&scratch,1)!=8 || preserved() || state.height[0]!=0) return __LINE__;
#ifdef TIDE_HOST
    printf("overwrite-before-commit status 8, height[0] reference=%a changed=%a\n",
           (double)expected.height[0],(double)state.height[0]);
#endif
    state.height[0]=expected.height[0];
    if(!preserved()) return __LINE__;
    return 0;
}
#ifndef __wasm32__
int main(void) {return test_abi();}
#endif
