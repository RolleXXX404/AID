#include "numbers.h"
#include "table.h"

static Real decode(Word bits) {
    Real value;
    __builtin_memcpy(&value,&bits,sizeof value);
    return value;
}

static Word encode(Real value) {
    Word bits;
    __builtin_memcpy(&bits,&value,sizeof bits);
    return bits;
}

int test_abi(void) {
    for (unsigned i=0;i<sizeof samples/sizeof samples[0];++i) {
        const struct Test *test=&samples[i];
        struct Guarded {
            Word left;
            Aid_Rotation out;
            Word right;
        } data={.left=11,.out={-17.0,23.0},.right=13};
        if (sincos_small(decode(test->x),&data.out)!=test->status) return 1;
        if (encode(data.out.sine)!=test->sine || encode(data.out.cosine)!=test->cosine) return 2;
        if (data.left!=11 || data.right!=13) return 3;
    }
    return 0;
}

int main(void) { return test_abi(); }
