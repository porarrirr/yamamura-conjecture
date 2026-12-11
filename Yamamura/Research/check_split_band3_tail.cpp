#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U=uint64_t;
using W=__uint128_t;
U mul(U a,U b,U m){return (W(a)*b)%m;}
U power(U a,U n,U m){U t=1;for(;n;n>>=1,a=mul(a,a,m))if(n&1)t=mul(t,a,m);return t;}
U pref(U a,U r,U p){
    std::vector<uint32_t> inv(r+1);
    if(r)inv[1]=1;
    U s=0,x=1;
    for(U j=1;j<=r;++j){
        if(j>1)inv[j]=p-mul(p/j,inv[p%j],p);
        x=mul(x,a,p);
        s=(s+mul(x,inv[j],p))%p;
    }
    return s;
}
U digit(U q,U p,U x){
    if(p<5 || p>=1000000000ULL || 3*p>q*q || q*q>=4*p ||
       x<2 || x>=p || power(x,q,p)!=1 ||
       (2*x*x+3*x+6)%p)throw std::runtime_error("not a valid order-q Band-3 row");
    U r=q*q-3*p, m=p*p, z=power(x,p,m);
    U zz=mul(z,z,m);
    U b=(z+mul(zz,(m+1)/2,m)+mul(mul(zz,z,m),power(3,p*(p-1)-1,m),m))%m;
    U full=(1+2*m-power(x,p,m)-power((1+m-x)%m,p,m))%m;
    if(b%p || full%p)throw std::runtime_error("first digits not integral");
    full/=p;
    U part=r<=p-1-r ? pref(x,r,p)
                    : (full+mul(x,pref(power(x,p-2,p),p-1-r,p),p))%p;
    return (1+b/p+mul((1+x+mul(x,x,p))%p,full,p)+mul(power(x,3,p),part,p))%p;
}
U direct(U q,U p,U x){
    U m=p*p,r=q*q-3*p;
    U err=(power(x,q,m)-1)/p;
    U deriv=mul(q,power(x,q-1,p),p);
    U z=x+p*((p-mul(err,power(deriv,p-2,p),p))%p);
    if(power(z,q,m)!=1)throw std::runtime_error("Hensel control");
    U base=0;
    for(U j=1;j<=3;++j)base=(base+mul(power(z,j,m),power(j,p*(p-1)-1,m),m))%m;
    U full=0,tail=0,t=1;
    std::vector<uint32_t> inv(p);
    inv[1]=1;
    for(U j=1;j<p;++j){
        if(j>1)inv[j]=p-mul(p/j,inv[p%j],p);
        t=mul(t,x,p);
        full=(full+mul(t,inv[j],p))%p;
        if(j==r)tail=full;
    }
    U block=1,ordinary=0;
    for(U i=0;i<3;++i){
        ordinary=(ordinary+mul(block,full,p))%p;
        block=mul(block,x,p);
    }
    if(base%p)throw std::runtime_error("direct first digit not integral");
    return (1+base/p+ordinary+mul(block,tail,p))%p;
}
int main(int argc,char** argv){
    bool verify=argc==2 && std::string(argv[1])=="--verify";
    U q,p,x;
    while(std::cin>>q>>p>>x){
        U v=digit(q,p,x);
        if(verify && v!=direct(q,p,x))throw std::runtime_error("independent prefix mismatch");
        std::cout<<q<<" "<<p<<" "<<x<<" "<<v<<std::endl;
    }
}
