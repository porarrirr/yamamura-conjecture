// Exact finite-field norm squareclasses; C++17, standard library only.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using V = std::vector<int>;
int red(int x) { int y=x%11; return y<0 ? y+11 : y; }

struct Field {
    V f;  // ascending, monic
    int d, size;
    explicit Field(V g) : f(std::move(g)), d(int(f.size())-1), size(1) {
        for (int i=0;i<d;++i) size*=11;
    }
    V digits(int x) const {
        V a(d);
        for (int i=0;i<d;++i) { a[i]=x%11; x/=11; }
        return a;
    }
    int encode(const V &a) const {
        int x=0;
        for (int i=d-1;i>=0;--i) x=x*11+red(a[i]);
        return x;
    }
    int xgen() const { return d==1 ? red(-f[0]) : 11; }
    int sub1(int a) const { return a%11==0 ? a+10 : a-1; }
    int byX(int a) const {
        // The fast large-field path iterates powers of X without d² work.
        V b(d); int t=a/(size/11);
        for (int i=0;i<d;++i) {
            b[i]=(i==0?0:a%11)-t*f[i];
            if (i>0) a/=11;
        }
        return encode(b);
    }
    int mul(int a, int b) const {
        if (a==xgen()) return byX(b);
        if (b==xgen()) return byX(a);
        auto A=digits(a), B=digits(b);
        V c(2*d-1);
        for (int i=0;i<d;++i) for(int j=0;j<d;++j) c[i+j]+=A[i]*B[j];
        for (int i=2*d-2;i>=d;--i) {
            int t=red(c[i]);
            for(int j=0;j<d;++j) c[i-d+j]-=t*f[j];
        }
        c.resize(d);
        return encode(c);
    }
    int power(int a, int64_t n) const {
        int r=1;
        for (;n;n/=2) { if (n%2) r=mul(r,a); a=mul(a,a); }
        return r;
    }
};

V primeDivisors(int n) {
    V p;
    for(int d=2;d*d<=n;++d) if(n%d==0) {
        p.push_back(d); while(n%d==0)n/=d;
    }
    if(n>1)p.push_back(n);
    return p;
}

struct Factor { V f; int order, multiplicity; };

using Row=std::vector<Factor>;
const std::vector<Row> rows = {
    {},
    {{{2,1},5,1}},
    {{{-3,1},5,1},{{-1,1},1,1}},
    {{{-5,1},5,1},{{-3,-1,1},120,1}},
    {{{-4,1},5,2},{{1,1,1},3,1}},
    {{{-5,3,2,-4,-1,1},80525,1}},
    {{{1,1},2,1},{{-3,1},5,1},{{-1,1},1,1},{{-5,5,-5,1},665,1}},
    {{{-3,4,-1,2,-5,5,-2,1},9743585,1}},
    {{{2,1},5,1},{{-3,1},5,1},{{4,5,3,5,-1,-2,1},885780,1}},
    {{{-1,1},1,1},{{1,1,1},3,1},{{3,-3,1},60,1},{{1,-1,1},6,1},{{4,-1,1},60,1}}
};

V polyMul(const V &a,const V &b) {
    V c(a.size()+b.size()-1);
    for(size_t i=0;i<a.size();++i)for(size_t j=0;j<b.size();++j)c[i+j]+=a[i]*b[j];
    for(auto &x:c)x=red(x);
    return c;
}

int main(int argc, char **argv) {
    const V counts{1,4,4,32,8,64400,432,7613424,186624,16};
    const V negatives{0,2,2,0,0,32200,144,3802064,92736,0};
    for (int b=1;b<=10;++b) {
        V prod{1};
        int period=1;
        std::vector<V> signs;
        for (auto factor:rows[b-1]) {
            for(int j=0;j<factor.multiplicity;++j)prod=polyMul(prod,factor.f);
            Field F(factor.f);
            int a=F.xgen(), ord=factor.order, h=(F.size-1)/2;
            // Exact root order. The independent Python check also tests irreducibility.
            assert(F.power(a,ord)==1);
            for(int r:primeDivisors(ord))assert(F.power(a,ord/r)!=1);
            period=std::lcm(period,ord);
            V sign(ord,1);
            if (ord!=1 && factor.multiplicity%2==1) {
                std::vector<uint8_t> square(F.size);
                if (ord==h) {
                    int z=1;
                    for(int i=0;i<h;++i) { assert(!square[z]); square[z]=1; z=F.byX(z); }
                    assert(z==1);
                } else {
                    // Remaining fields have at most 121 elements.
                    assert(F.size<=121);
                    for(int z=1;z<F.size;++z)square[F.mul(z,z)]=1;
                }
                int z=1;
                for(int i=0;i<ord;++i) {
                    int diff=F.sub1(z);
                    sign[i] = diff==0 ? 0 : square[diff]==square[F.sub1(a)] ? 1 : -1;
                    z=F.byX(z);
                }
                assert(z==1);
                // Independently cross-check sampled rows with Euler's criterion.
                for(int i=1;i<ord;i+=1+ord/97) {
                    int lhs=F.power(F.sub1(F.power(a,i)),h);
                    int rhs=F.power(F.sub1(a),h);
                    assert(sign[i]==(lhs==0 ? 0 : lhs==rhs ? 1 : -1));
                }
            }
            signs.push_back(std::move(sign));
        }
        assert(int(prod.size())==b);
        for(int j=1;j<=b;++j)assert(red(j*prod[j-1])==b);
        int count=0, neg=0;
        for (int q=1;q<=period;++q) if(std::gcd(q,period)==1) {
            int sign=1;
            for (const auto &v:signs)
                sign*=v[int64_t(q)*q%v.size()];
            assert(sign==1||sign==-1);
            ++count; neg+=(sign==-1);
        }
        assert(count==counts[b-1] && neg==negatives[b-1]);
        for (int j=1;j<argc;++j) {
            int q=std::stoi(argv[j]);
            assert(q>0);
            if (std::gcd(q,period)!=1)continue;
            int sig=1;
            for(const auto &v:signs)sig*=v[int64_t(q)*q%v.size()];
            std::cout<<"sample "<<b<<" "<<q<<" "<<sig<<"\n";
        }
        std::cout<< b<<" period "<<period<<" negative "<<neg<<" / "<<count<<"\n";
    }
}
