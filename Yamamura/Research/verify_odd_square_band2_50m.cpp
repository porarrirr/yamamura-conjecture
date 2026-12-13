// Independent replay: exact binary-window endpoints, quadratic power
// recurrence, and the Jacobi algorithm (rather than scanning with Euler).
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using U=std::uint64_t;
using W=__uint128_t;
static U mul(U x,U y,U p){return W(x)*y%p;}
static U pw(U x,U t,U p) {
    U y=1;
    for(;t;t/=2,x=mul(x,x,p)) if(t%2)y=mul(x,y,p);
    return y;
}
static U root(U x) {
    U l=0,r=UINT64_C(1)<<32;
    while(r>l+1){U m=(l+r)/2;if(W(m)*m<=x)l=m;else r=m;}
    return l;
}
static int jacobi(U x,U y) {
    int res=1; x%=y;
    while(x) {
        while(!(x%2)){x/=2;if(y%8==3||y%8==5)res=-res;}
        if(x%4==3&&y%4==3)res=-res;
        U aux=x;x=y%x;y=aux;
    }
    return y==1?res:0;
}
static std::vector<U> primes(U x) {
    std::vector<bool> keep(x+1,true);
    std::vector<U> v;
    for(U i=2;i<=x;i++)if(keep[i]){
        v.push_back(i);
        for(U j=i*i;j<=x;j+=i)keep[j]=false;
    }
    return v;
}
int main(int argc,char**argv) {
    if(argc!=2)return 2;
    std::ifstream input(argv[1]);
    constexpr U start=1284239, end=50000000;
    const auto trial=primes(end);
    U next=start,total=0,used=0,blocks=0;
    for(std::string row;std::getline(input,row);) {
        std::istringstream line(row);
        std::string tag;U lo,hi;
        if(!(line>>tag>>lo>>hi)||tag!="cert"||lo!=next||hi<lo||hi>end)return 2;
        ++blocks;next=hi+1;
        std::vector<U> pvals;
        for(U p;line>>p;) {
            if(p<5 || 2*W(p)>lo*lo || 3*W(p)<=hi*hi) return 2;
            for(U d:trial){if(d*d>p)break;if(p%d==0)return 2;}
            pvals.push_back(p);++used;
        }
        if(!line.eof())return 2;
        for(U M=1;M<=hi*hi;M*=2) {
            // 6M < 4q² < 7M, then make both endpoints odd.
            const U a=std::max(lo,root(6*M/4)+1)|1;
            const U b=std::min(hi,root((7*M-1)/4));
            if(a>b)continue;
            const U count=(b-a)/2+1;
            total+=count;
            U left=count;
            std::vector<bool> covered(count,false);
            for(U p:pvals) {
                U value=pw(2,a*a,p), step=pw(2,4*a+4,p);
                for(U i=0;i<count;i++) {
                    if(!covered[i] && jacobi(3*(value+1),p)==-1) {
                        covered[i]=true; --left;
                    }
                    value=mul(value,step,p);step=mul(step,256,p);
                }
                if(!left)break;
            }
            if(left){std::cerr<<"uncovered odd square root in "<<lo<<".."<<hi<<"\n";return 1;}
        }
    }
    if(next!=end+1 || total!=5496822 || used!=280 || blocks!=21)return 2;
    std::cout<<"Independent replay: "<<total<<" odd roots, "<<used
             <<" prime checks, "<<blocks<<" contiguous blocks\n";
}
