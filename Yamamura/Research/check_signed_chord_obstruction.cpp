// Independent exact check of the two stationary digits from PR #471.
// Only these two roots are evaluated, not the entire split/nonsplit packet.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;

static U mul(U a, U b, U m) {
    return static_cast<U>(static_cast<W>(a)*b % m);
}

static U modpow(U a, U e, U m) {
    U b=1;
    for (; e; e/=2) {
        if (e%2) b=mul(a,b,m);
        a=mul(a,a,m);
    }
    return b;
}

int main() {
    constexpr U n=7137ULL*7137, p=67915693, q=p*p;
    static_assert(n>p/2 && n<p);
    constexpr std::array<U,2> xs={41678604,30971853}, expected={43337472,23607830};
    for (U d=2; d*d<=p; ++d) assert(p%d!=0);
    assert(6*(1ULL<<25)<=4*n && 4*n<7*(1ULL<<25));
    std::array<U,2> lifts{}, powers{1,1}, values{1,1};
    for (std::size_t i=0; i<xs.size(); ++i) {
        assert(modpow(xs[i],n,p)==1);
        lifts[i]=modpow(xs[i],p,q);
        assert(lifts[i]%p==xs[i] && modpow(lifts[i],n,q)==1);
    }
    // One inverse per denominator modulo p, then a Newton lift to p^2.
    std::vector<std::uint32_t> inv(n+1);
    inv[1]=1;
    for (U j=1; j<=n; ++j) {
        if (j!=1) inv[j]=static_cast<std::uint32_t>(p-((p/j)*inv[p%j])%p);
        const U correction=(2+q-j*inv[j])%q;
        const U inv2=mul(inv[j],correction,q);
        if (j<=100 || j%1000000==0) assert(mul(j,inv2,q)==1);
        for (std::size_t i=0; i<xs.size(); ++i) {
            powers[i]=mul(powers[i],lifts[i],q);
            values[i]=(values[i]+mul(powers[i],inv2,q))%q;
        }
    }
    const U w=mul((p+1-xs[1])%p,modpow((p+1-xs[0])%p,p-2,p),p);
    const U ch=modpow(w,n,p);
    for (std::size_t i=0; i<xs.size(); ++i) {
        assert(values[i]==p*expected[i] && expected[i]!=0);
    }
    assert(w==33229713 && ch==21096478 && ch!=1 && ch!=p-1);
    std::cout << "n=" << n << " p=" << p << " digits=" << values[0]/p
              << "," << values[1]/p << " ratio=" << w << " ratio^n=" << ch << '\n';
}
