// Exact band-2 lower-layer scan. No probable-prime calls or floating point.
// g++ -O3 -std=c++17 check_individual_band2_range.cpp -o /tmp/individual-band2
// /tmp/individual-band2 10000000
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
static U mul(U a,U b,U p) { return Wide(a)*b%p; }
static U power(U a,U e,U p) {
    U r=1;
    while(e){if(e&1)r=mul(r,a,p);a=mul(a,a,p);e>>=1;}
    return r;
}
static bool prime(U x,const std::vector<U>& small) {
    if(x<2)return false;
    for(U p:small) {
        if(p*p>x)break;
        if(x%p==0)return x==p;
    }
    return true;
}
static bool q3(U n) {
    U m=1;
    while(m<=n/2)m*=2;
    return 6*m<4*n && 4*n<7*m;
}
static int sign(U q, U p, U inverse3) {
    U v=mul((power(2,q,p)+1)%p,inverse3,p);
    U w=power(v,(p-1)/2,p);
    if(w!=p-1 && w>1) std::abort();
    return w==p-1?-1:int(w);
}

int main(int argc,char**argv) {
    const U from=1284239, to=argc>1?std::strtoull(argv[1],nullptr,10):10000000;
    const bool all = argc>2 && std::string_view(argv[2])=="--whole-all";
    const bool whole = all || (argc>2 && std::string_view(argv[2])=="--whole");
    if(to<from || to>50000000 || (argc>2 && !whole))return 2;
    std::vector<std::uint8_t> a(to+1,1);
    std::vector<U> small;
    a[0]=a[1]=0;
    for(U p=2;p<=to;p++)if(a[p]) {
        small.push_back(p);
        for(U j=p*p;j<=to;j+=p)a[j]=0;
    }
    U total=0, proofs=0, tests=0, max_tests=0;
    for(U lo=from;lo<=to;) {
        // One common band-2 interval for the entire block:
        // [lo,hi], hi/lo <= 6/5 < sqrt(3/2).
        U hi=std::min(to,lo*6/5);
        U p=(hi*hi/3+1)|1;
        std::vector<U> missing, used_primes;
        for(U q=lo|1;q<=hi;q+=2)if((all||a[q])&&q3(q*q))missing.push_back(q);
        U count=missing.size(), used=0;
        total+=count;
        for(;!missing.empty() && 2*p<=lo*lo && used<128;p+=2) {
            if(!prime(p,small))continue;
            ++used;
            used_primes.push_back(p);
            // p != 3; inverse computed in F_p.
            U inverse3=power(3,p-2,p);
            missing.erase(std::remove_if(missing.begin(),missing.end(),[&](U q) {
                if (whole) return sign(q*q,p,inverse3)==-1;
                // Whole-product +1 at the SAME prime; lower layer -1.
                return sign(q,p,inverse3)==-1 && sign(q*q,p,inverse3)==1;
            }),missing.end());
        }
        proofs+=count-missing.size();
        tests+=used;
        max_tests=std::max(max_tests,used);
        std::cout<<lo<<".."<<hi<<": roots "<<count<<"; primes "<<used
                 <<"; missing "<<missing.size()<<"\n";
        std::cout<<"cert "<<lo<<" "<<hi;
        for (U witness : used_primes) std::cout<<" "<<witness;
        std::cout<<"\n";
        if(!missing.empty()) {
            for(U q:missing)std::cout<<"missing "<<q<<"\n";
            return 1;
        }
        lo=hi+1;
    }
    std::cout<<(all?"whole product, all roots; ":whole?"whole product, prime roots; ":"individual layer; ")<<"roots "<<total<<"; covered "<<proofs<<"; test primes "<<tests
             <<"; max per block "<<max_tests<<"\n";
}
