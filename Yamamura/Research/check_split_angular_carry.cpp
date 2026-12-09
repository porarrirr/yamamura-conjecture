// Exact split critical-value carry sweep for the actual harmonic F_n.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using i64 = std::int64_t;
using u128 = __uint128_t;

u64 power(u64 a, u64 k, u64 p) {
    u64 r=1;
    for (; k; k>>=1,a=u128(a)*a%p) if (k&1) r=u128(r)*a%p;
    return r;
}
u64 inverse(u64 a, u64 m) {
    i64 x=0,y=1,b=m;
    while (a) {
        const i64 q=b/i64(a),r=b%i64(a),z=x-q*y;
        b=a; a=r; x=y; y=z;
    }
    assert(b==1);
    return (x%i64(m)+i64(m))%i64(m);
}
std::vector<u64> factors(u64 a) {
    std::vector<u64> out;
    for (u64 q=2; q<=a/q; ++q) if (a%q==0) {
        out.push_back(q);
        do { a/=q; } while (a%q==0);
    }
    if (a>1) out.push_back(a);
    return out;
}
bool prime(u64 p) { return p>1 && factors(p)==std::vector<u64>{p}; }
u64 generator(u64 p) {
    const auto qs=factors(p-1);
    for (u64 g=2; g<p; ++g)
        if (std::all_of(qs.begin(),qs.end(),[&](u64 q){return power(g,(p-1)/q,p)!=1;}))
            return g;
    assert(false); return 0;
}
u64 order(u64 z,u64 n,u64 p,const std::vector<u64>& qs) {
    for (u64 q:qs) while (n%q==0 && power(z,n/q,p)==1) n/=q;
    return n;
}
bool q3(u64 n) {
    u64 t=1; while (2*t<=n) t*=2;
    return 6*t<=4*n && 4*n<7*t;
}
u64 direct_carry(u64 z,u64 p) {
    return ((power(z,p,p*p)+p*p-z)%(p*p))/p;
}
std::vector<u32> carry_table(u64 p,u64 g) {
    const u64 c=direct_carry(g,p);
    std::vector<u32> table(p+1);
    table[p]=p-1; // C_p(p) = -1 modulo p
    u64 a=1, v=0;
    for (u64 i=0;i<p-1;++i) {
        table[a]=v;
        v=(g*v+a*c+(g*a)/p)%p;
        a=g*a%p;
    }
    assert(a==1 && v==0);
    return table;
}

struct Sweep { std::vector<u64> zeros; u64 complement; };
Sweep sweep(u64 n,u64 p,u64 g) {
    assert(p<=200000000 && (p-1)%n==0 && ((p-1)/n)%2==0);
    const auto table=carry_table(p,g);
    const u64 m=(p-1)/n, h=power(g,n,p), step=power(g,m,p);
    Sweep out{{},1};
    for (u64 j=1,y=g,z=step;j<n;++j,y=y*g%p,z=z*step%p) {
        i64 s=1;
        for (u64 i=0,x=y;i<m/2;++i,x=x*h%p)
            s+=i64(table[x-1])-i64(table[x+1]);
        const u64 v=(s%i64(p)+i64(p))%i64(p);
        if (!v) out.zeros.push_back(z);
        else out.complement=out.complement*v%p;
    }
    return out;
}
// p=n+k+1, k|n: sweep only the split roots of X^n-1.
Sweep partial(u64 n,u64 k,u64 p,u64 g) {
    assert(k<n && n%k==0 && p==n+k+1 && p<=200000000);
    const auto table=carry_table(p,g);
    const u64 m=(p-1)/k, h=power(g,k,p), r=power(g,m,p), gi=inverse(g,p);
    Sweep out{{},1};
    for (u64 j=1,y=gi,z=r;j<k;++j,y=y*gi%p,z=z*r%p) {
        i64 s=0;
        for (u64 i=0,x=y;i<m/2;++i,x=x*h%p)
            s+=i64(table[x-1])-i64(table[x+1]);
        const u64 small=(s%i64(p)+i64(p))%i64(p);
        const u64 v=(1+u64(table[z-1])+p-u64(table[z])+z*small)%p;
        if (!v) out.zeros.push_back(z);
        else out.complement=out.complement*v%p;
    }
    return out;
}
// Weighted finite logarithm for every split root when n<p.
Sweep weighted(u64 n,u64 k,u64 p,u64 g) {
    assert(k==std::gcd(n,p-1) && n<p && p<=200000000);
    const auto table=carry_table(p,g);
    const u64 t=n/k,m=(p-1)/k,h=power(g,k,p),step=power(g,m,p);
    const u64 ht=power(h,t,p), gt=power(g,t,p);
    std::vector<u32> inv;
    if (t>3) {
        inv.assign(p,0);inv[1]=1;
        for (u64 a=2;a<p;++a) inv[a]=p-(p/a)*inv[p%a]%p;
    }
    Sweep out{{},1};
    for (u64 j=1,y=g,yt=gt,z=step;j<k;++j,y=y*g%p,yt=yt*gt%p,z=z*step%p) {
        u64 s=1;
        for (u64 i=0,x=y,xt=yt;i<m;++i,x=x*h%p,xt=xt*ht%p) {
            assert(x!=1);
            const u64 w=t==1 ? 1 : (t==3 ? (1+x+x*x)%p : (xt+p-1)*inv[x-1]%p);
            const u64 v=(u64(table[x-1])+p-u64(table[x]))%p;
            s=(s+w*v)%p;
        }
        if (!s) out.zeros.push_back(z);
        else out.complement=out.complement*s%p;
    }
    return out;
}
u64 eval(u64 n,u64 z,u64 m) {
    u64 r=0;
    for (u64 k=n;k;k--) r=(u128(r)*z+inverse(k,m))%m;
    return (u128(r)*z+1)%m;
}

struct Field {
    u64 q; std::vector<i64> gamma;
    unsigned base=0, eta=1, oddmask=0;
};
const std::vector<Field> fields={
    {31,{-1,-1,0}}, {43,{-4,-3,-3}}, {109,{-1,-1,0}},
    {127,{-3,-1,-2}}, {157,{-15,-12,-11}}, {223,{-3,-1,-2}},
    {229,{-3,-3,-2}}, {283,{-11,-11,-10}}, {433,{-9,-7,-8}},
    {457,{-15,-13,-14}}, {601,{-19,9,16}}, {691,{-14,-5,-5}},
    {811,{-3,-1,-2}}, {1051,{-11,-11,-10}}, {1069,{-12,-11,-11}},
    {151,{1,3,3,2,2},3,2,1}, {241,{4,3,3,3,3},3,2,2},
    {251,{0,-2,-2,1,0},3,2,2}, {571,{0,-1,-2,1,0},3,2,1},
    {641,{1,-2,-2,-3,2},3,2,1}
};
struct Cut { Field field; std::vector<unsigned> lab; unsigned digit; unsigned mask; };
unsigned rot(unsigned a,unsigned k,unsigned l) { k%=l; return ((a<<k)|(a>>(l-k)))&((1U<<l)-1); }
std::vector<Cut> cuts(u64 s) {
    std::vector<Cut> out;
    const auto fs=factors(s);
    for (const auto& f:fields) if (s%f.q==0) {
        const unsigned l=f.gamma.size();
        const u64 q=f.q,g=f.base?f.base:generator(q),e=(q-1)/l;
        std::vector<unsigned> lab(q,l);
        std::vector<u64> w(l);
        for (unsigned j=0;j<l;++j) w[j]=power(g,j*e,q);
        for (u64 x=1;x<q;++x)
            lab[x]=std::find(w.begin(),w.end(),power(x,e,q))-w.begin();
        assert(lab[2]==0 && lab[3]!=0 && lab[q-1]==0);
        unsigned val=f.eta^rot(f.eta,lab[3],l);
        for (u64 r:fs) if (r!=3 && r!=q) val^=rot(val,l-lab[r%q],l);
        if (!val) continue;
        unsigned mask=f.oddmask;
        if (!mask) {
            unsigned bit=0;
            for (;bit<l;++bit) if ((f.gamma[bit]&1)==0) break;
            assert(l==3 && bit<l);
            mask=1U<<bit;
        }
        out.push_back({f,std::move(lab),val,mask});
    }
    return out;
}
struct Signed {u64 q; unsigned j; unsigned a; unsigned b;};
std::vector<Signed> signed_pairs(u64 n,u64 p,u64 g,const std::vector<u64>& roots,
                                 const std::vector<Cut>& choice) {
    std::vector<Signed> out;
    if (roots.size()!=2) return out;
    const auto qs=factors(n);
    const u64 a=order(roots[0],n,p,qs),b=order(roots[1],n,p,qs);
    for (const auto& c:choice) {
        const u64 q=c.field.q;
        const unsigned ldeg=c.field.gamma.size();
        if (a%q || b%q) continue; // focus on two actual labelled odd places
        const u64 w=power(g,(p-1)/q,p);
        std::vector<u64> wq(q,1);
        std::vector<u64> eta(ldeg);
        for (u64 i=1;i<q;++i) {
            wq[i]=wq[i-1]*w%p;
            eta[c.lab[i]]=(eta[c.lab[i]]+wq[i])%p;
        }
        std::vector<i64> gamma(ldeg);
        for (unsigned j=0;j<ldeg;++j) {
            i64 s=0;
            for (unsigned i=0;i<ldeg;++i) s+=c.field.gamma[i]*i64(eta[(i+j)%ldeg]);
            gamma[j]=(s%i64(p)+i64(p))%i64(p);
            assert(gamma[j]);
        }
        const auto getlab=[&](u64 z,u64 d){
            const auto i=std::find(wq.begin(),wq.end(),power(z,d/q,p))-wq.begin();
            assert(i>0 && u64(i)<q);
            return c.lab[i];
        };
        const unsigned l=getlab(roots[0],a),r=getlab(roots[1],b);
        if (l==r) continue;
        for (unsigned j=0;j<ldeg;++j) {
            const unsigned mask=rot(c.mask^rot(c.mask,1,ldeg),j,ldeg);
            if (__builtin_popcount(mask&c.digit)%2==0) continue;
            const u64 left=gamma[(j+l)%ldeg]*inverse(gamma[(j+l+1)%ldeg],p)%p;
            const u64 right=gamma[(j+r)%ldeg]*inverse(gamma[(j+r+1)%ldeg],p)%p;
            if (power(left*right%p,(p-1)/2,p)==p-1) out.push_back({q,j,l,r});
        }
    }
    return out;
}
void show(u64 n,u64 p,u64 g,const Sweep& a,const std::vector<Signed>& ss,bool split=true) {
    assert(a.zeros.size()==2);
    const u64 v=eval(n,a.zeros[0],p*p),w=eval(n,a.zeros[1],p*p);
    assert(v%p==0 && w%p==0);
    const u64 U=a.complement*(v/p)%p*(w/p)%p;
    std::cout<<"n="<<n<<" p="<<p<<" g="<<g
             <<" roots="<<a.zeros[0]<<","<<a.zeros[1]
             <<" orders="<<order(a.zeros[0],n,p,factors(n))<<","<<order(a.zeros[1],n,p,factors(n))
             <<" singular_digits="<<v/p<<","<<w/p<<(split?" complement=":" split_complement=")<<a.complement
             <<(split?" unit=":" split_unit=")<<U<<(split?" Euler=":" split_Euler=")<<power(U,(p-1)/2,p);
    for (auto x:ss) std::cout<<" [q="<<x.q<<" beta="<<x.j<<" labels="<<x.a<<","<<x.b<<"]";
    std::cout<<std::endl;
}
void reference() {
    u64 cnt=0,partialcnt=0;
    for (u64 p=5;p<160;++p) if (prime(p)) {
        const u64 g=generator(p);
        const auto table=carry_table(p,g);
        for (u64 x=0;x<=p;++x) assert(table[x]==direct_carry(x,p));
        for (u64 n=3;n<p;n+=2) if ((p-1)%n==0) {
            const u64 r=power(g,(p-1)/n,p);
            const auto a=sweep(n,p,g);
            std::vector<u64> z;
            u64 u=1;
            for (u64 j=1,w=r;j<n;++j,w=w*r%p) {
                const u64 b=eval(n,w,p);
                if (!b) z.push_back(w);
                else u=u*b%p;
                ++cnt;
            }
            assert(a.zeros==z && a.complement==u);
        }
    }
    for (u64 p=7;p<180;++p) if (prime(p)) {
        const u64 g=generator(p);
        for (u64 k=3;2*k<p-1;k+=2) if ((p-1)%k==0) {
            const u64 n=p-1-k,r=power(g,(p-1)/k,p);
            const auto a=partial(n,k,p,g);
            std::vector<u64> z;
            u64 u=1;
            for (u64 j=1,w=r;j<k;++j,w=w*r%p) {
                const u64 b=eval(n,w,p);
                if (!b) z.push_back(w);
                else u=u*b%p;
                ++partialcnt;
            }
            assert(a.zeros==z && a.complement==u);
        }
    }
    u64 weightedcnt=0;
    for (u64 p=7;p<80;++p) if (prime(p)) {
        const u64 g=generator(p);
        for (u64 n=3;n<p;n+=2) {
            const u64 k=std::gcd(n,p-1),r=power(g,(p-1)/k,p);
            const auto a=weighted(n,k,p,g);
            std::vector<u64> z;
            u64 u=1;
            for (u64 j=1,w=r;j<k;++j,w=w*r%p) {
                const u64 b=eval(n,w,p);
                if (!b) z.push_back(w);
                else u=u*b%p;
                ++weightedcnt;
            }
            assert(a.zeros==z && a.complement==u);
        }
    }
    std::cout<<"direct weighted split critical comparisons "<<weightedcnt<<'\n';
    std::cout<<"direct partially split critical comparisons "<<partialcnt<<'\n';
    std::cout<<"direct critical comparisons "<<cnt<<'\n';
    for (const auto& [s,p]:std::vector<std::pair<u64,u64>>{
           {327,213859},{1323,7001317}}) {
        const u64 n=s*s,g=generator(p);
        const auto a=sweep(n,p,g);
        const auto b=signed_pairs(n,p,g,a.zeros,cuts(s));
        assert(a.zeros.size()==2);
        if (s==327) assert(!b.empty() && a.complement==47856);
        else assert(b.empty());
        show(n,p,g,a,b);
    }
}
void scan_weighted(u64 maxs,u64 maxp,u64 maxt,u64 mins) {
    u64 tried=0,eligible=0,pairs=0,signed_ct=0;
    for (u64 s=mins|1;s<=maxs;s+=2) {
        const u64 n=s*s;
        if (!q3(n)) continue;
        const auto choice=cuts(s);
        if (choice.empty()) continue;
        for (u64 t=3;t<=maxt;t+=2) if (n%t==0) {
            const u64 k=n/t;
            if (std::none_of(choice.begin(),choice.end(),[&](const Cut& c){return k%c.field.q==0;}))
                continue;
            for (u64 r=t+1;r<=t+11 && r*k+1<=maxp;r+=2) {
                const u64 p=r*k+1;
                if (std::gcd(r,t)!=1 || !prime(p)) continue;
                ++tried;
                const u64 g=generator(p);
                bool possible=false;
                for (const auto& c:choice) if (k%c.field.q==0) {
                    const u64 q=c.field.q,w=power(g,(p-1)/q,p);
                    const unsigned l=c.field.gamma.size();
                    std::vector<u64> eta(l),chars(l);
                    for (u64 i=1,z=w;i<q;++i,z=z*w%p)
                        eta[c.lab[i]]=(eta[c.lab[i]]+z)%p;
                    for (unsigned j=0;j<l;++j) {
                        i64 x=0;
                        for (unsigned i=0;i<l;++i) x+=c.field.gamma[i]*i64(eta[(i+j)%l]);
                        chars[j]=power((x%i64(p)+i64(p))%i64(p),(p-1)/2,p);
                    }
                    if (std::any_of(chars.begin(),chars.end(),[&](u64 x){return x!=chars[0];})) possible=true;
                }
                if (!possible) continue;
                ++eligible;
                const auto a=weighted(n,k,p,g);
                if (a.zeros.size()!=2) continue;
                ++pairs;
                const auto b=signed_pairs(n,p,g,a.zeros,choice);
                if (b.empty())continue;
                ++signed_ct; show(n,p,g,a,b,false);
            }
        }
    }
    std::cout<<"weighted: "<<tried<<" prime pairs; "<<eligible<<" split-part sweeps; "<<pairs
             <<" split-part double columns; "<<signed_ct<<" signed split-part columns\\n";
}
int main(int argc,char**argv) {
    if (argc==2 && std::string(argv[1])=="--partial-reference") {
        const u64 s=5409,n=s*s,k=n/3,p=n+k+1,g=generator(p);
        assert(p==39009709 && prime(p) && q3(n) && g==6);
        const auto a=partial(n,k,p,g);
        assert((a.zeros==std::vector<u64>{1885497,12850582}));
        assert(a.complement==5632196);
        const auto b=signed_pairs(n,p,g,a.zeros,cuts(s));
        assert(!b.empty() && b[0].q==601 && b[0].j==2 && b[0].a==1 && b[0].b==0);
        show(n,p,g,a,b,false);
        return 0;
    }
    if (argc<4) { reference(); return 0; }
    const u64 maxs=std::stoull(argv[1]),maxp=std::stoull(argv[2]),maxm=std::stoull(argv[3]);
    const u64 mins=argc>4?std::stoull(argv[4]):3;
    const bool mixed=argc>5 && std::string(argv[5])=="partial";
    if (argc>5 && std::string(argv[5])=="weighted") {
        scan_weighted(maxs,maxp,maxm,mins);
        return 0;
    }
    u64 tried=0,selected=0,actual_pairs=0,signed_ct=0;
    for (u64 s=mins|1;s<=maxs;s+=2) {
        const u64 n=s*s;
        if (!q3(n)) continue;
        const auto choice=cuts(s);
        if (choice.empty()) continue;
        for (u64 m=2;m<=maxm;++m) {
            if (mixed && (m<4 || n%(m-1))) continue;
            const u64 k=mixed?n/(m-1):n;
            const u64 p=m*k+1;
            if (p>maxp || !prime(p)) continue;
            if (mixed && std::none_of(choice.begin(),choice.end(),[&](const Cut& c){
                    return k%c.field.q==0;})) continue;
            ++tried;
            const u64 g=generator(p);
            // If all conjugate beta signs are +1 no signed cut can use p.
            // Do not spend a sweep on that rational prime.
            bool possible=false;
            for (const auto& c:choice) {
                if (k%c.field.q) continue;
                const u64 q=c.field.q,w=power(g,(p-1)/q,p);
        const unsigned ldeg=c.field.gamma.size();
                std::vector<u64> eta(ldeg);
                for (u64 i=1,z=w;i<q;++i,z=z*w%p)
                    eta[c.lab[i]]=(eta[c.lab[i]]+z)%p;
                std::vector<u64> chars(ldeg);
                for (unsigned j=0;j<ldeg;++j) {
                    i64 t=0;
                    for (unsigned i=0;i<ldeg;++i) t+=c.field.gamma[i]*i64(eta[(i+j)%ldeg]);
                    chars[j]=power((t%i64(p)+i64(p))%i64(p),(p-1)/2,p);
                }
                if (std::any_of(chars.begin(),chars.end(),[&](u64 x){return x!=chars[0];})) possible=true;
            }
            if (!possible) continue;
            ++selected;
            const auto a=mixed?partial(n,k,p,g):sweep(n,p,g);
            if (a.zeros.size()!=2) continue;
            ++actual_pairs;
            const auto b=signed_pairs(n,p,g,a.zeros,choice);
            if (b.empty()) continue;
            ++signed_ct; show(n,p,g,a,b,!mixed);
        }
    }
    std::cout<<"scanned "<<tried<<" prime pairs; computed "<<selected
             <<(mixed?" split-part columns; ":" full columns; ")<<actual_pairs<<" double columns; "
             <<signed_ct<<" signed columns\n";
}
