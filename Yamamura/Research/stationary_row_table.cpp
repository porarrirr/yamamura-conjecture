#include <cstdio>
#include <cstdlib>
#include <gmpxx.h>

struct pair_mp { mpz_class x, dx; };
static pair_mp segment(unsigned long q, unsigned long a, unsigned long lo, unsigned long hi) {
    if (hi-lo<=24) {
        pair_mp s{1,0};
        for (auto j=lo;j<hi;++j) {
            auto b=a+q*j;
            s.dx*=b; s.dx+=s.x; s.x*=b;
        }
        return s;
    }
    auto m=lo+(hi-lo)/2;
    auto A=segment(q,a,lo,m),B=segment(q,a,m,hi);
    return {A.x*B.x,A.dx*B.x+A.x*B.dx};
}

// Usage: stationary_row_table n d output.raw, where d divides n.
// The signed length + big-endian magnitude pairs are GMP raw format.
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    auto n=std::strtoul(argv[1],nullptr,10);
    auto d=std::strtoul(argv[2],nullptr,10);
    if(!d || !n || n>4294967295UL || n%d)return 2;
    FILE* f=std::fopen(argv[3],"wb");
    if(!f)return 3;
    for(unsigned long a=1;a<=d;++a) {
        auto s=segment(d,a,0,n/d);
        if(!mpz_out_raw(f,s.x.get_mpz_t()) || !mpz_out_raw(f,s.dx.get_mpz_t()))return 4;
    }
    return std::fclose(f)!=0;
}
