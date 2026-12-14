// All b<p, all p=1 (mod 3) up to a cutoff: H_b meets both Phi_3 and Phi_9?
// No specialized libraries.  The X^3-z test detects nonsplit orbits as well.
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;

struct Ring {
    u64 p, rat;
    explicit Ring(u64 p): p(p), rat(UINT64_MAX/p) {}
    inline u64 red(u64 t) const {
        u64 r=t-u64((u128(t)*rat)>>64)*p;
        return r>=p?r-p:r;
    }
    u64 power(u64 x, u64 n) const {
        u64 r=1;
        while(n) {
            if (n&1) r=red(r*x);
            x=red(x*x);
            n>>=1;
        }
        return r;
    }
    u64 cube_root() const {
        for (u64 x=2;x<p;++x) {
            u64 w=power(x,(p-1)/3);
            if (w!=1) return w;
        }
        std::abort();
    }
    // For X^3=z, Norm(a+bX+cX^2)=a^3+z b^3+z^2 c^3-3zabc.
    bool ninth(const u64 t[9],u64 z) const {
        u64 v[3];
        for (int j=0;j<3;++j) v[j]=red(t[j]+z*red(t[j+3]+z*t[j+6]));
        u64 a=v[0],b=v[1],c=v[2];
        return red(power(a,3)+z*power(b,3)+red(z*z)*power(c,3)+3*p-
                   red(3*z*red(red(a*b)*c)))==0;
    }
};

int main(int argc,char **argv) {
    int limit=(argc==2)?std::atoi(argv[1]):1000000;
    assert(limit>=19 && limit<=1000000);
    std::vector<bool> prime(limit+1,true);
    for (int i=2;i*i<=limit;++i) if (prime[i])
        for (int j=i*i;j<=limit;j+=i) prime[j]=false;
    u64 calls=0, digits=0, cubic=0, both=0;
    for (int p=7;p<=limit;p+=6) if (prime[p]) {
        ++calls;digits+=p-1;
        Ring F(p);
        const u64 x=F.cube_root(), y=F.red(x*x);
        assert(x!=1 && F.red(x*y)==1 && F.red(x+y+1)==0);
        u64 a=0,b=0,f=1;
        // Accumulate each residue only to the last requested cubic hit.
        u64 u[9]={},v[9]={1,1,1,1,1,1,1,1,1},t[9];
        int done=0;
        for (int m=1;m<p;++m) {
            a=F.red(u64(m)*y*a+f);
            b=F.red(u64(m)*x*b+f);
            f=F.red(f*m);
            if (a && b) continue;
            ++cubic;
            for (;done<m;++done) {
                int i=done+1, r=i%9;
                u[r]=F.red(u[r]*i+v[r]);v[r]=F.red(v[r]*i);
            }
            for (int j=0;j<9;++j) t[j]=F.red(u[j]*F.power(v[j],p-2));
            if (F.ninth(t,x)||F.ninth(t,y)) {
                std::cout << "pair " << p << ' ' << m << '\n';
                ++both;
            }
        }
    }
    std::cout << "counts " << calls << ' ' << digits << ' ' << cubic << ' ' << both << '\n';
}
