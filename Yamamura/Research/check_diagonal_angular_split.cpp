// Exact split part of the actual conductor-793 angular control.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <array>
#include <string>
#include <vector>

using u64=std::uint64_t;
using u32=std::uint32_t;
using u128=__uint128_t;
using i64=std::int64_t;

u64 power(u64 x,u64 n,u64 p) {
    u64 v=1;
    for (;n;n>>=1,x=u128(x)*x%p) if (n&1) v=u128(v)*x%p;
    return v;
}
u64 below_digit(u64 p,u64 b) {
    constexpr u64 n=50936769;
    assert(p*p>n && p<n);
    const u64 z=p-b,Z=power(z,p,p*p),m=n/p,r=n%p;
    assert(z!=1 && Z%p==z);
    const auto cp=[&](u64 a){return ((power(a,p,p*p)+p*p-a)%(p*p))/p;};
    std::vector<u32> inv(r+1);
    if (r>=1) inv[1]=1;
    for (u64 j=2;j<=r;++j) inv[j]=p-(p/j)*inv[p%j]%p;
    u64 part=0;
    for(u64 j=1,x=z;j<=r;++j,x=x*z%p) part=(part+x*inv[j])%p;
    const u64 L=(cp(z-1)+p-cp(z))%p;
    const u64 S=((p+1-power(z,m,p))*L+(p+power(z,m,p)-power(z,m+1,p))*part)
                %p*power((1+p-z)%p,p-2,p)%p;
    u64 R=p+p*S;
    for (u64 i=1,x=Z;i<=m;++i,x=u128(x)*Z%(p*p)) {
        u64 u=power(i,p-2,p);
        u=(u128(u)*(p*p+2-i*u))%(p*p);
        R=(R+u128(x)*u)%(p*p);
    }
    assert(R%p==0);
    return (R%(p*p))/p;
}
int main(int argc,char**argv) {
    if (argc==2 && std::string(argv[1])=="--below") {
        const std::array<std::array<u64,3>,7> rows{{
            {65027,18429,4249}, {128467,363,115457}, {556687,373692,63443},
            {7836427,6884435,1095627}, {10448569,7386737,2739599},
            {12532573,10785675,8807145}, {16700581,3627557,12616556}}};
        for (const auto& a:rows) assert(below_digit(a[0],a[1])==a[2]);
        std::cout<<"seven below-degree stationary digits PASS"<<std::endl;
        return 0;
    }
    constexpr u64 s=7137,n=s*s,k=n/3,p=67915693,g=5;
    assert(p==n+k+1 && k%3==0 && n==50936769);
    assert(6*(1ULL<<25)<=4*n && 4*n<7*(1ULL<<25));
    for (u64 j=2;j<=p/j;++j) assert(p%j);
    assert(p-1==4*27*13*13*61*61);
    for (u64 q:{2,3,13,61}) assert(power(g,(p-1)/q,p)!=1);
    std::vector<u32> C(p+1);
    C[p]=p-1;
    const u64 c=((power(g,p,p*p)+p*p-g)%(p*p))/p;
    for (u64 i=0,x=1,u=0;i<p-1;++i) {
        C[x]=u;
        u=(g*u+x*c+(g*x)/p)%p;
        x=g*x%p;
    }
    // n=3k, p=4k+1; use the exact reflected finite-log relation.
    const u64 ginv=power(g,p-2,p),h=power(g,k,p),step=power(g,4,p);
    std::vector<u64> zeros;
    u64 product=1;
    for (u64 j=1,y=ginv,z=step;j<k;++j,y=y*ginv%p,z=z*step%p) {
        i64 small=0;
        for (u64 x:{y,y*h%p}) small+=i64(C[x-1])-i64(C[x+1]);
        const u64 sum=(small%i64(p)+i64(p))%i64(p);
        const u64 f=(1+u64(C[z-1])+p-u64(C[z])+z*sum)%p;
        if (f) product=product*f%p;
        else zeros.push_back(z);
    }
    assert((zeros==std::vector<u64>{41678604,30971853}));
    assert(product==54541366);
    for (u64 z:zeros)
        for (u64 q:{3,13,61}) assert(power(z,k/q,p)!=1);
    std::cout<<"split residues 41678604 and 30971853; exact complement "<<product<<"\n";
}
