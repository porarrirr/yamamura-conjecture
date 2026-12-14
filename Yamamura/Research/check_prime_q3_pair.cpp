// Complete, exact F_n census at two p=4q^2+1 primes. C++17, GCC/Clang __int128.
// No large tables with --powers. Default allocates at most 1.70 GB.
// Proof, scope and commands: research/strategies/prime-q3-pair-recovery.md
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using U = std::uint64_t;
using W = unsigned __int128;
static void check(bool b) { if (!b) { std::cerr << "check failed\n"; std::abort(); } }
static bool prime(U p) {
    if (p < 2) return false;
    for (U d=2; d*d<=p; ++d) if (p%d==0) return false;
    return true;
}
static U power(U x,U e,U m) {
    U y=1;
    for (; e; e>>=1,x=W(x)*x%m) if (e&1) y=W(y)*x%m;
    return y;
}
static U leg(U a,U p) { return power(a,(p-1)/2,p); }

struct Sample {
    U q, x, y, jx, jy, dx, dy, lower, upper, unit, discr;
};
static const Sample examples[] = {
    {7537,125507416,87045360,13007456,12299704,18619654,196655495,
     224107961,55924237,1174408,226931875},
    {14557,796978626,123941603,187098138,165236698,639156625,474099724,
     685717455,156363392,324660890,342647276}
};

// a[t]=(t^p-t)/p mod p. For t=uv<p use a[t]=u*a[v]+v*a[u] mod p.
// Each block's 'fac' entries are zero at primes, a prime divisor otherwise.
static std::vector<std::uint32_t> table(U p) {
    const U h=(p+1)/2, width=32768;
    check(h<width*width);
    std::vector<std::uint32_t> a(h+1);
    std::vector<std::uint16_t> fac(width),pr;
    for (U i=2; i*i<=h; ++i) if (!fac[i]) {
        pr.push_back(i);
        for (U j=i*i; j<width; j+=i) fac[j]=1;
    }
    for (U l=0; l<=h; l+=width) {
        U r=std::min(l+width,h+1);
        std::fill(fac.begin(),fac.end(),0);
        for (U d:pr) {
            if (d*d>=r) break;
            for (U j=std::max(d*d,(l+d-1)/d*d); j<r; j+=d) fac[j-l]=d;
        }
        for (U i=std::max<U>(2,l); i<r; ++i) {
            U d=fac[i-l];
            if (d) {
                U v=i/d;
                a[i]=(a[d]*v+a[v]*d)%p;
            } else {
                U w=power(i,p,p*p);
                check(w%p==i);
                a[i]=w/p;
            }
        }
    }
    check(U(a[h-1])+a[h]==p-1);
    return a;
}

// A direct evaluation of F_n at an integral lift modulo p^2. The
// numerator after j steps is j! F_j and T=(j-1)! x^j before the update.
static U digit(U n,U p,U root,bool raw) {
    U m=p*p, z=power(root,p,m);
    check(power(z,n,m)==1 && z%p==root);
    U x=raw?root:z, N=1,D=1,T=x;
    for (U j=1; j<=n; ++j) {
        N=(W(j)*N+T)%m;
        D=W(j)*D%m;
        T=W(j)*(W(x)*T%m)%m;
    }
    check(N%p==0 && D%p!=0);
    U d=N/p*power(D%p,p-2,p)%p;
    std::cout<<"root "<<root<<" Teich "<<z<<" F/p "<<d<<" F mod p^2 "<<p*d<<"\n";
    check(d!=0);
    return d;
}

static void run(Sample s,bool powers) {
    U q=s.q,n=q*q,p=4*n+1,M=1;
    while (M<=n/2) M*=2;
    check(prime(q) && prime(p) && 3*M<2*n && 4*n<7*M && p<1000000000);
    check(power(16,n,p)==1 && power(16,q,p)!=1);
    check(power(16,s.jx,p)==s.x && power(16,s.jy,p)==s.y);
    check(s.jx%q && s.jy%q && s.jx%q!=s.jy%q && (s.jx+s.jy)%q!=0);
    std::cout<<"q "<<q<<" n "<<n<<" p "<<p<<" "<<(powers?"powers":"grid")<<"\n";
    U R=1,S=1,N=0,nx=0,ny=0;
    auto record=[&](U val,U x) {
        ++N;
        if (val) S=S*val%p;
        else if (x==s.x) ++nx;
        else if (x==s.y) ++ny;
        else check(false);
    };
    if (powers) {
        // Independent traversal x=16^j. Four p-th powers, no sieve table.
        U u=1,x=1;
        for (U j=1; j<n; ++j) {
            u=2*u%p; x=16*x%p;
            U v=2*q*u%p;
            // Representatives of 1-u,1+u,1-v,1+v modulo p suffice.
            U sum=0;
            for (U t:{p+1-u,u+1,p+1-v,v+1}) sum=(sum+power(t%p,p,p*p))%(p*p);
            U value=(p*p+4+p-sum)%(p*p);
            check(value%p==0);
            value/=p;
            if (j%q==0) { check(value!=0); R=R*value%p; }
            record(value,x);
        }
    } else {
        // Gaussian lattice representatives u=i+2qj, v=2qi-j.
        auto a=table(p);
        auto value=[&](U u,U v) {
            check(2<=u && 2<=v && u<=2*n && v<=2*n);
            return (1+2*p+U(a[u-1])+a[v-1]-a[u+1]-a[v+1])%p;
        };
        for (U j0=0; j0<q; j0+=32)
            for (U i=1; i<=q; ++i)
                for (U j=j0; j<std::min(j0+32,q); ++j) {
                    U u=i+2*q*j,v=2*q*i-j;
                    if (u==1) continue;
                    U f=value(u,v);
                    record(f,f?0:power(u,4,p));
                }
        // Lower regular factor in a different order than the grid.
        U step=power(2,q,p),z=1;
        for (U i=1; i<q; ++i) {
            z=z*step%p;
            U w=2*q*z%p;
            U f=value(std::min(z,p-z),std::min(w,p-w));
            check(f!=0); R=R*f%p;
        }
    }
    check(N==n-1 && nx==1 && ny==1);
    S=S*power(R,p-2,p)%p;
    check(R==s.lower && S==s.upper);
    U dx=digit(n,p,s.x,powers),dy=digit(n,p,s.y,powers);
    check(dx==s.dx && dy==s.dy);
    U upper=S*dx%p*dy%p, unit=R*upper%p,discr=n*unit%p;
    check(unit==s.unit && discr==s.discr && leg(upper,p)==1);
    if (q==14557) check(power(371107862,2,p)==discr && leg(unit,p)==1);
    else check(leg(unit,p)==p-1);
    std::cout<<"checked "<<N<<" regular factors "<<R<<" "<<S
             <<" upper unit "<<upper<<" product unit "<<unit
             <<" disc unit "<<discr<<" PASS\n"<<std::flush;
}
int main(int argc,char** argv) {
    check(argc==1 || (argc==2 && std::string(argv[1])=="--powers"));
    for (auto s:examples) run(s,argc==2);
}
