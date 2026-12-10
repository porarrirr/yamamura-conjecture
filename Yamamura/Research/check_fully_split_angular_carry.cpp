// Independently evaluate the entire split mask and nonzero product by
// the exact carry sweep of #469. Input n p must have p=k*n+1, k even.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U=uint64_t;
using W=__uint128_t;
using I=int64_t;

static void need(bool cond,const char* msg) { if(!cond) throw std::runtime_error(msg); }
static U power(U a,U e,U m) {
    U r=1;
    for(;e;e>>=1,a=U(W(a)*a%m)) if(e&1) r=U(W(r)*a%m);
    return r;
}
static std::vector<U> factors(U n) {
    std::vector<U> d;
    for(U r=2;r<=n/r;++r) if(n%r==0) {
        d.push_back(r);
        while(n%r==0) n/=r;
    }
    if(n>1) d.push_back(n);
    return d;
}
static U generator(U p) {
    auto qs=factors(p-1);
    for(U g=2;g<p;++g)
        if(std::all_of(qs.begin(),qs.end(),[&](U q){return power(g,(p-1)/q,p)!=1;}))
            return g;
    throw std::runtime_error("no generator");
}
// Independent constant-space variant for m=2.  Write A(t)=t^p mod p².
// Averaging the finite logarithm at ±t gives
// F_n(t²) = 1 + (2 + A(t-1) - A(t+1))/p modulo p.
static void adjacent(U n,U p) {
    need(p<=500000000 && p==2*n+1 && factors(p)==std::vector<U>{p},"need p=2n+1 prime");
    const U P=p*p;
    U old=power(1,p,P), mid=power(2,p,P), comp=1;
    std::vector<U> roots;
    for(U t=2;t<=n;++t) {
        U next=power(t+1,p,P);
        U diff=(2+old+P-next)%P;
        need(diff%p==0,"nonintegral Fermat difference");
        const U v=(1+diff/p)%p;
        if(v) comp=comp*v%p;
        else roots.push_back(t*t%p);
        old=mid;
        mid=next;
    }
    std::sort(roots.begin(),roots.end());
    std::cout<<roots.size()<<" "<<comp;
    for(U z:roots) std::cout<<" "<<z;
    std::cout<<"\n";
}

static void depths(U n,U p,U z,U w,bool lift) {
    need(z<p && w<p,"depth roots must be prime-field representatives");
    const U M=p*p, size=4096, m=lift?p:M;
    if(lift) { z=power(z,p,M); w=power(w,p,M); }
    std::vector<U> pre(size+1);
    U x=0,y=0;
    for(U hi=n;hi;) {
        U lo=hi>size?hi-size:0;
        pre[0]=1;
        for(U j=lo+1;j<=hi;++j) pre[j-lo]=U(W(pre[j-lo-1])*j%m);
        U inv=power(pre[hi-lo],lift?p-2:p*(p-1)-1,m);
        for(U j=hi;j>lo;--j) {
            U a=U(W(inv)*pre[j-lo-1]%m);
            if(lift) a=U(W(a)*(M+2-U(W(a)*j%M))%M);
            x=U(W(x+a)*z%M);
            y=U(W(y+a)*w%M);
            inv=U(W(inv)*j%m);
        }
        hi=lo;
    }
    x=(1+x)%M; y=(1+y)%M;
    need(x%p==0 && y%p==0,"depth requested for nonstationary root");
    std::cout<<x/p<<" "<<y/p<<"\n";
}

int main(int argc,char**argv) {
    try {
        if(argc==4 && std::string(argv[1])=="--adjacent") {
            adjacent(std::stoull(argv[2]),std::stoull(argv[3])); return 0;
        }
        if(argc==6 && (std::string(argv[1])=="--depth" || std::string(argv[1])=="--depth-lift")) {
            U n=std::stoull(argv[2]),p=std::stoull(argv[3]);
            need(p>n && p<=500000000 && factors(p)==std::vector<U>{p},"unsupported depth prime");
            depths(n,p,std::stoull(argv[4]),std::stoull(argv[5]),std::string(argv[1])=="--depth-lift"); return 0;
        }
        need(argc==3,"usage: carry n p, --adjacent n p, or --depth n p z w");
        U n=std::stoull(argv[1]),p=std::stoull(argv[2]);
        need(n>1 && n%2 && p>n && p<=500000000 && (p-1)%n==0 &&
             factors(p)==std::vector<U>{p},"unsupported split pair");
        U g=generator(p), m=(p-1)/n, step=power(g,m,p),h=power(g,n,p);
        U shift=((power(g,p,p*p)+p*p-g)%(p*p))/p;
        const U half=(p-1)/2;
        std::vector<uint32_t> C(half+1);
        U a=1,c=0;
        // Each ±1 class is met once. C(p-x) = -1-C(x) mod p.
        for(U j=0;j<half;++j) {
            if(a<=half) C[a]=c;
            else C[p-a]=p-1-c;
            c=(g*c+a*shift+(a*g)/p)%p;
            a=a*g%p;
        }
        need(a==p-1 && c==p-1,"half-carry loop did not reach -1");
        const auto carry=[&](U t) -> U {
            if(t<=half) return C[t];
            return p-1-C[p-t];
        };
        U comp=1;
        std::vector<U> roots;
        for(U j=1,y=g,z=step;j<n;++j,y=y*g%p,z=z*step%p) {
            I value=1;
            for(U i=0,t=y;i<m/2;++i,t=t*h%p)
                value+=I(carry(t-1))-I(carry(t+1));
            U v=U((value%I(p)+I(p))%I(p));
            if(v) comp=comp*v%p;
            else roots.push_back(z);
        }
        std::sort(roots.begin(),roots.end());
        std::cout<<roots.size()<<" "<<comp;
        for(U z:roots) std::cout<<" "<<z;
        std::cout<<"\n";
    } catch(const std::exception& e) {
        std::cerr<<e.what()<<"\n";
        return 1;
    }
}
