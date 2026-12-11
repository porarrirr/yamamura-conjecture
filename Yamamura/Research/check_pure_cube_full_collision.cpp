#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using V=__uint128_t;
static U mul(U a,U b,U m){return V(a)*b%m;}
static U power(U a,U b,U m){
  U z=1;
  for (;b;b>>=1,a=mul(a,a,m)) if (b&1) z=mul(z,a,m);
  return z;
}
static U term(U p,U r,U u,U tail,U m){
  U sum=0, shortsum=0;
  std::vector<unsigned> inverses(p);
  inverses[1]=1;
  for(U k=2;k<p;++k) inverses[k]=p-mul(p/k,inverses[p%k],p);
  U a=1;
  // Full and short finite logarithms, independently expanded; no folding
  // of the p-power multiple terms until the last step.
  for(U k=1;k<p;++k){
    a=mul(a,r,p);
    const U v=mul(a,inverses[k],p);
    sum=(sum+v)%p;
    if(k<=tail) shortsum=(shortsum+v)%p;
  }
  U coef=(1+r+power(r,2,p)+power(r,3,p))%p;
  U rest=(1+mul(coef,sum,p)+mul(power(r,4,p),shortsum,p))%p;
  U value=p*rest;
  for(U j=1;j<=4;++j){
    // p^2 is 1 modulo 2,3,4, so the inverse is
    // (1+(j-1)*p^2)/j. Cross-check the modular arithmetic.
    const U iv=(1+(j-1)*m)/j;
    if(mul(j,iv,m)!=1) throw std::logic_error("inverse");
    const U z=power(u,p*j,m);
    value=(value+mul(z,iv,m))%m;
  }
  return value;
}
int main(){
  constexpr U p=86093443,m=p*p,n=387420489,d=43046721;
  if(n/p!=4||p-1!=2*d) throw std::logic_error("band");
  for(U r:{50500327ULL,41325464ULL}){
    if(power(r,d,p)!=1||r==1) throw std::logic_error("torsion");
    U t=(power(r,d,m)-1)/p;
    U inv=power(mul(d,power(r,d-1,p),p),p-2,p);
    U u=(m+r-p*mul(t,inv,p))%m;
    if(power(u,d,m)!=1||u%p!=r) throw std::logic_error("lift");
    U value=term(p,r,u,n%p,m);
    if(!value||value%p) throw std::logic_error("expected depth one");
    unsigned j=0;
    for(U v=d;v>1;v/=3) ++j;
    for(U v=d;v>1 && power(r,v/3,p)==1;v/=3) --j;
    std::cout<<r<<" "<<j<<" "<<u<<" "<<value<<" "<<value/p<<"\n";
  }
}
