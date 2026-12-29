/* Each declaration is the generated interface, checked independently below. */
#include <stdint.h>
#include <stddef.h>
#include <stdatomic.h>

#define CHECK(test) do { if (!(test)) return 1 + (__LINE__ % 254); } while (0)
_Static_assert(sizeof(Aid_Cell)==64 && _Alignof(Aid_Cell)==64, "cache line");
_Static_assert(offsetof(Aid_Cell,kind)==4 && offsetof(Aid_Cell,tag)==16, "prefix");
_Static_assert(offsetof(Aid_Cell,value)==32 && offsetof(Aid_Cell,flags)==48, "suffix");
_Static_assert(sizeof(Aid_Span)==32 && _Alignof(Aid_Span)==16, "span");

static int check_cell(uint32_t flags) {
    Aid_Cell cell;
    unsigned char *bytes=(unsigned char*)&cell;
    for (unsigned i=0; i<64; ++i) bytes[i]=0x5a;
    _Atomic uint32_t tail=UINT32_MAX;
    uint32_t result=write_cell(&cell,&tail,0,UINT64_MAX,0xdeadbeef,flags);
    CHECK(result==(flags>255));
    CHECK(tail==(result ? UINT32_MAX : 0));
    if (!result) CHECK(cell.kind==7 && cell.tag==UINT64_MAX && cell.value==0xdeadbeef && cell.flags==flags);
    for (unsigned i=0; i<64; ++i) {
        if (result) CHECK(bytes[i]==0x5a);
        else if (i<4 || (i>=8 && i<16) || (i>=24 && i<32) || (i>=40 && i<48) || i>=52)
            CHECK(bytes[i]==0);
    }
    return 0;
}

static int check_span(uint64_t a, uint64_t b) {
    Aid_Span q;
    unsigned char *bytes=(unsigned char*)&q;
    for (unsigned i=0; i<32; ++i) bytes[i]=0xa5;
    _Atomic uint32_t tail=41;
    Aid_AddressResult result=make_span(&q,&tail,42,a,b);
    CHECK(result==(b>UINT64_MAX-a ? Aid_AddressResult_Overflow : Aid_AddressResult_Ready));
    CHECK(tail==(result ? 41u : 42u));
    if (!result) {
        CHECK(q.base==a && q.limit==a+b && q.bytes==b);
        for (unsigned i=16; i<24; ++i) CHECK(bytes[i]==0);
    } else {
        for (unsigned i=0; i<32; ++i) CHECK(bytes[i]==0xa5);
    }
    CHECK(span_bytes(a,b)==(a>b ? 0 : b-a));
    return 0;
}

static int check_client(void) {
    uint32_t heads[] = {0, 1, 16, UINT32_MAX-16, UINT32_MAX};
    uint32_t distances[] = {0, 1, 2, 15, 16, 17, 18, UINT32_MAX};
    for (unsigned i=0; i<5; ++i) {
        for (unsigned j=0; j<8; ++j) {
            uint32_t h=heads[i], d=distances[j];
            _Atomic uint32_t tail=h+d;
            CHECK(observe_cq(&tail,h)==(d<=16 ? d : 17));
            CHECK(tail==h+d);
        }
    }
    for (unsigned mode=0; mode<3; ++mode) {
        for (unsigned wide=0; wide<2; ++wide) {
            _Atomic uint32_t tail=UINT32_MAX;
            Aid_NotifySqe sqe={9, 8, 7, 6, 5, 4, 3, 2};
            uint64_t handle=(uint64_t)UINT32_MAX+wide;
            CHECK(Aid_valid_HandleWord(handle)==!wide);
            Aid_NotifyResult status=post_notify(&sqe,&tail,0,42,handle,123,mode);
            CHECK(status==(wide ? Aid_NotifyResult_WideHandle :
                          mode>1 ? Aid_NotifyResult_BadMode : Aid_NotifyResult_Ok));
            CHECK(tail==(status ? UINT32_MAX : 0));
            if (status) {
                CHECK(sqe.command==9 && sqe.user_data==8 && sqe.handle==7 && sqe.mask==6);
                CHECK(sqe.arg2==5 && sqe.arg3==4 && sqe.arg4==3 && sqe.arg5==2);
            } else {
                CHECK(sqe.command==28u+mode && sqe.user_data==42 && sqe.handle==handle);
                CHECK(sqe.mask==(mode ? 0u : 123u) && !(sqe.arg2|sqe.arg3|sqe.arg4|sqe.arg5));
            }
        }
    }
    const Aid_Completion cqe={10, UINT64_MAX, 12, 13};
    for (unsigned mask=0; mask<16; ++mask) {
        _Atomic uint32_t head=UINT32_MAX;
        uint32_t result=accept_cqe(&cqe,&head,0,10+(mask&1),UINT64_MAX-((uint64_t)(mask&2)<<32),
                                   12+(mask&4),13+(mask&8));
        CHECK(result==((mask&1) ? 1u : (mask&2) ? 2u : (mask&4) ? 3u : (mask&8) ? 4u : 0u));
        CHECK(head==(mask ? UINT32_MAX : 0));
    }
    return 0;
}

int main(void) {
    /* Each call is individually within the depth bound. Exercise full
       expression chains, nested loans and early exits across 32 calls. */
    const uint32_t deep_row = 12;
    _Atomic uint32_t deep_signal = 9;
    CHECK(deep_read(&deep_row, &deep_signal) == 14);
    CHECK(deep_return(0) == 1);
    CHECK(deep_return(7) == 7);
    int client = check_client();
    if (client) return client;
    for (uint32_t n=0;n<10;++n) CHECK(attempts(n)==(n==0 ? 1u : n>4 ? 5u : n));
    CHECK(attempts(UINT32_MAX)==5);
    for(unsigned success=0;success<2;++success) {
        _Atomic uint32_t tail=UINT32_MAX,ready=success ? 0x80000000u : 0;
        uint32_t payload=3;
        CHECK(try_offer(&payload,&tail,0,&ready,42)==(success ? Aid_Offer_Sent : Aid_Offer_Busy));
        CHECK(payload==(success ? 42u : 3u) && tail==(success ? 0u : UINT32_MAX));
    }
    uint32_t sizes[]={0,1,4095,4096,4097,UINT32_MAX};
    for(unsigned i=0;i<6;++i) {
        uint32_t used=sizes[i];
        Aid_Buffer buffer={used, 37};
        CHECK(append_one(&buffer)==(used<4096 ? used+1u : 0u));
        CHECK(buffer.used==used+(used<4096) && buffer.flags==37);
    }
    for (unsigned attempt=0;attempt<4;attempt++) {
        uint64_t baseline=attempt>=2 ? UINT64_MAX : 41;
        Aid_Counter object={7,baseline};
        uint32_t status=advance(&object,attempt%2 ? 8 : 7);
        CHECK(status==(attempt%2 ? 1u : baseline==UINT64_MAX ? 2u : 0u));
        CHECK(object.key==7 && object.count==baseline+(status==0));
        Aid_Counter out={90,91};
        _Atomic uint32_t h=UINT32_MAX,t=21;
        CHECK(relay_counter(&object,&h,0,&out,&t,22)==0);
        CHECK(h==0 && t==22 && out.key==object.key && out.count==object.count);
        uint32_t fields[4]={UINT32_MAX,22,33,44};
        CHECK(update_row(fields,attempt)==(attempt ? 0u : UINT32_MAX));
        CHECK(fields[0]==(attempt ? 0u : UINT32_MAX));
        CHECK(fields[1]==22 && fields[2]==33 && fields[3]==44);
    }
    for (uint32_t x=0;x<32;++x) {
        CHECK(ring_position(x,0)==(x<4 ? 8u+4*x : 0u));
        CHECK(ring_position(x,1)==(x<4 ? 64u+8*x : 0u));
        CHECK(classify_word(x)==(x<2 ? 100u : x<10 ? 200u : x<13 ? x : 300u));
        CHECK(known_channel(x)==(x==7 || x==9 ? x : 0));
        CHECK(lane_index(x)==(x<4 ? x : 4));
        CHECK(Aid_valid_PriorityCode(x)==(x>=10 && x<=12));
    }
    CHECK(classify_word(UINT32_MAX)==300);
    for (unsigned mode=1;mode<=4;mode*=2) {
        uint32_t data=99;
        _Atomic uint32_t tail=91;
        Aid_Route code=command(&data,&tail,92,mode);
        CHECK(code==(mode==4 ? Aid_Route_Refused : Aid_Route_Sent));
        CHECK(tail==(mode==4 ? 91u : 92u));
        CHECK(data==(mode==1 ? 28u : mode==2 ? 29u : 99u));
    }
    const uint64_t row[4]={UINT64_MAX,1,7,9};
    uint64_t copied[4]={0};
    _Atomic uint32_t head=UINT32_MAX,tail=17;
    CHECK(copy_words(row,&head,0,copied,&tail,18)==0);
    CHECK(head==0 && tail==18);
    for (unsigned i=0;i<4;i++) CHECK(copied[i]==row[i]);
    for (unsigned n=0;n<=8;n++) {
        uint64_t sum=0;
        if (n<=4) for (unsigned i=0;i<n;++i) sum+=row[i];
        CHECK(sum_prefix(row,n)==sum);
    }
    CHECK(sum_prefix(row,UINT32_MAX)==0);
    const uint64_t values[] = {0, 1, 255, 256, UINT32_MAX, 1ull<<32, 1ull<<63, UINT64_MAX-1, UINT64_MAX};
    for (unsigned i=0; i<9; ++i) {
        uint32_t v = (uint32_t)values[i];
        CHECK(Aid_valid_Lane(v)==(v<4));
        CHECK(lane_or_first(v)==(v<4 ? v : 0));
        CHECK(lane_index(v)==(v<4 ? v : 4));
        CHECK(pick(row,v)==(v<4 ? row[v] : 0));
        CHECK(known_channel(v)==(v==7 || v==9 ? v : 0));
        CHECK(bump_checked(v)==(v<=UINT32_MAX-2 ? v+2 : v));
        int failure = check_cell((uint32_t)values[i]);
        if (failure) return failure;
        for (unsigned j=0; j<9; ++j) {
            failure=check_span(values[i],values[j]);
            if (failure) return failure;
        }
    }
    return 0;
}
