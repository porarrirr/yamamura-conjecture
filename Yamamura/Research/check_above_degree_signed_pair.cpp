// Exact standalone certificate; no floating point or external libraries.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using i64 = std::int64_t;
using u128 = __uint128_t;
using Vec = std::vector<u64>;

u64 mul(u64 a, u64 b, u64 m) { return (u128(a) * b) % m; }
u64 power(u64 a, u64 e, u64 m) {
    u64 s = 1;
    for (; e; e /= 2, a = mul(a,a,m)) if (e % 2) s = mul(s,a,m);
    return s;
}
u64 inverse(u64 a, u64 m) {
    i64 x = 0, y = 1, b = m;
    while (a) {
        i64 q = b / i64(a);
        const u64 r = b % i64(a);
        const i64 z = x - q*y;
        b = a; a = r; x = y; y = z;
    }
    assert(b == 1);
    return (x % i64(m) + i64(m)) % i64(m);
}
bool prime(u64 p) {
    if (p < 2) return false;
    for (u64 j = 2; j <= p/j; ++j) if (p % j == 0) return false;
    return true;
}

// Evaluates all entries sum_j a[j] * root^(i*j) modulo p.
Vec dft(const Vec& a, u64 root, u64 p) {
    const u64 n = a.size();
    if (n == 1) return Vec{a[0]};
    u64 r = 2;
    while (n % r) ++r;
    const u64 m = n/r;
    std::vector<Vec> w(r);
    for (u64 j = 0; j < r; ++j) {
        Vec b(m);
        for (u64 k = 0; k < m; ++k) b[k] = a[j+r*k];
        w[j] = dft(b,power(root,r,p),p);
    }
    Vec out(n);
    for (u64 i = 0, x = 1; i < n; ++i, x=x*root%p) {
        u64 t = 1, s = 0;
        for (u64 j = 0; j < r; ++j, t=t*x%p) s += t*w[j][i%m];
        out[i] = s%p;
    }
    return out;
}

u64 at(const Vec& a, u64 x, u64 p) {
    u64 s = 0;
    for (auto j=a.rbegin(); j!=a.rend(); ++j) s = (mul(s,x,p) + *j) % p;
    return s;
}

int main() {
    constexpr u64 q=109, n=106929, p=213859, w=4, d=35643;
    assert(prime(3) && prime(q) && prime(p));
    assert(n==327*327 && d==3*q*q && n==3*d && p==2*n+1);
    assert(6*(1<<16)<=4*n && 4*n<7*(1<<16));
    assert(power(w,n,p)==1 && power(w,n/q,p)!=1 && power(w,n/3,p)!=1);
    Vec coeff(n+1);
    coeff[0]=1; coeff[1]=1;
    for (u64 j=2; j<=n; ++j) coeff[j]=p-(p/j)*coeff[p%j]%p;
    Vec cyclic(coeff.begin(),coeff.end()-1);
    cyclic[0]=(cyclic[0]+coeff[n])%p;
    const auto row=dft(cyclic,w,p);
    Vec zeros;
    u64 complement=1;
    for (u64 i=1, x=w; i<n; ++i,x=x*w%p) {
        if (i<30) assert(at(coeff,x,p)==row[i]); // cross-check transform orientation
        if (!row[i]) zeros.push_back(x);
        else complement=complement*row[i]%p;
    }
    assert(zeros.size()==2);
    if (zeros[0]!=168354) std::swap(zeros[0],zeros[1]);
    assert((zeros==Vec{168354,129298}));
    assert(complement==47856);

    Vec lifts(n+1);
    lifts[0]=1;
    for (u64 j=1; j<=n; ++j) lifts[j]=inverse(j,p*p);
    Vec v;
    for (const u64 z: zeros) {
        assert(power(z,d,p)==1 && power(z,d/3,p)!=1 && power(z,d/q,p)!=1);
        // The actual Teichmueller representative and the stationary integer
        // representative must give the same evaluation modulo p^2.
        const u64 a=at(lifts,z,p*p), zz=power(z,p,p*p);
        assert(power(zz,d,p*p)==1 && a==at(lifts,zz,p*p));
        assert(a && a%p==0);
        v.push_back(a/p);
    }
    assert((v==Vec{201986,60269}));
    const u64 unit=complement*v[0]%p*v[1]%p;
    assert(unit==174388 && power(unit,(p-1)/2,p)==p-1);

    const u64 wq=power(w,n/q,p);
    const auto label=[](u64 a){
        for (unsigned j=0; j<3; ++j)
            if (power(a,(q-1)/3,q)==power(6,j*((q-1)/3),q)) return j;
        assert(false); return 3U;
    };
    assert(label(2)==0 && label(3)==1);
    std::array<u64,3> periods{};
    for (u64 a=1; a<q; ++a) periods[label(a)]=(periods[label(a)]+power(wq,a,p))%p;
    std::array<u64,3> gamma{}, chi{};
    for (unsigned j=0; j<3; ++j) gamma[j]=(2*p-periods[j]-periods[(j+1)%3])%p;
    for (unsigned j=0; j<3; ++j) {
        const u64 ratio=gamma[(j+2)%3]*inverse(gamma[j],p)%p; // beta_2
        chi[j]=power(ratio,(p-1)/2,p);
    }
    std::array<unsigned,2> places{};
    for (unsigned j=0; j<2; ++j) {
        const auto zq=power(zeros[j],d/q,p); // actual order d, not n
        u64 a=1;
        while (a<q && power(wq,a,p)!=zq) ++a;
        assert(a<q);
        places[j]=label(a);
    }
    assert((places==std::array<unsigned,2>{1,2}));
    assert(chi[places[0]]==1 && chi[places[1]]==p-1);
    assert(label(q-1)==0); // distinct cubic labels cannot be conjugate inverse roots
    std::cout<<"PASS: two different cubic labels within conductor "<<d
             <<", above-degree p="<<p<<", beta_2 sign -1, local unit "<<unit<<"\n";
}
