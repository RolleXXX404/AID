#if WIDTH_BITS == 32
#define WORD uint32_t
#define TRIALS trials32
#define CHECKED checked32
#define WINDOW aid_window_from_surface32
#define FLAT from_surface32
#else
#define WORD uint64_t
#define TRIALS trials64
#define CHECKED checked64
#define WINDOW aid_window_from_surface64
#define FLAT from_surface64
#endif

extern uint32_t FLAT(const WORD *, WORD *);

static uint32_t CHECKED(const WORD *a, size_t n, size_t w, size_t h, size_t p,
                        size_t x, size_t y, WORD *b, size_t count) {
    if (!fits(a, n, w, h, p, x, y, b, count, sizeof(WORD))) return 100;
    return WINDOW(a + y * p + x, b, p);
}

static int TRIALS(void) {
    static WORD a[1024], second[1024], original[1024], flat[64], reference[64], out[66];
    for (unsigned trial = 0; trial < 1024; ++trial) {
        size_t x = trial % 5, y = trial / 5 % 4;
        size_t w = 8 + x + (trial / 20) % 3, h = 8 + y + (trial / 60) % 3;
        size_t p = w + trial % 19, n = (h - 1) * p + w;
        CHECK(n <= 1024);
        for (size_t i = 0; i < n; ++i) {
            original[i] = a[i] = (WORD)random_word();
            second[i] = ~a[i];
        }
        for (size_t r = 0; r < 8; ++r)
            for (size_t c = 0; c < 8; ++c) {
                size_t index = (y + r) * p + x + c;
                flat[8*r+c] = second[index] = a[index];
            }
        uint32_t expected = FLAT(flat, reference);
        CHECK(expected == 0);
        for (unsigned attempt = 0; attempt < 2; ++attempt) {
            for (size_t i = 0; i < 66; ++i) out[i] = trial;
            const WORD *src = attempt ? second : a;
            CHECK(CHECKED(src,n,w,h,p,x,y,out+1,64) == expected);
            CHECK(out[0] == trial && out[65] == trial);
            for (size_t i = 0; i < 64; ++i) {
                CHECK(out[i+1] == reference[i]);
                CHECK(out[i+1] == flat[(i%8)*8+i/8]);
            }
        }
        for (size_t i = 0; i < 66; ++i) out[i] = trial;
        CHECK(CHECKED(a,n-1,w,h,p,x,y,out+1,64) == 100);
        CHECK(CHECKED(a,n,w,h,w-1,x,y,out+1,64) == 100);
        CHECK(CHECKED(a,n,w,h,p,w-7,y,out+1,64) == 100);
        CHECK(CHECKED(a,n,w,h,p,x,h-7,out+1,64) == 100);
        CHECK(CHECKED(a,n,w,h,SIZE_MAX,x,y,out+1,64) == 100);
        CHECK(CHECKED(a,n,w,h,p,x,y,out+1,63) == 100);
        CHECK(CHECKED(a,n,w,h,p,x,y,a,64) == 100);
        CHECK(CHECKED(a,n,w,h,p,x,y,a+n-1,64) == 100);
        for (size_t i = 0; i < n; ++i) CHECK(a[i] == original[i]);
        for (size_t i = 0; i < 66; ++i) CHECK(out[i] == trial);
    }
    return 0;
}
#undef WORD
#undef TRIALS
#undef CHECKED
#undef FLAT
#undef WINDOW
