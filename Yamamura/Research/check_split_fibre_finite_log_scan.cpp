#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <limits>
using U=std::uint64_t;using V=__uint128_t;
U mul(U a,U b,U p){return V(a)*b%p;}
U powm(U a,U b,U p){U c=1;for(;b;b>>=1,a=mul(a,a,p))if(b&1)c=mul(c,a,p);return c;}
bool prime(U p){if(p%2==0)return p==2;for(U d=3;d*d<=p;d+=2)if(p%d==0)return false;return p>1;}
std::vector<U> pf(U q){std::vector<U> z;for(U d=2;d*d<=q;d++)if(q%d==0){z.push_back(d);while(q%d==0)q/=d;}if(q>1)z.push_back(q);return z;}
U gen(U p){auto f=pf(p-1);for(U x=2;x<p;x++)if(std::all_of(f.begin(),f.end(),[&](U d){return powm(x,(p-1)/d,p)!=1;}))return x;std::abort();}
bool zero(U s,const std::vector<U>& w,U p,U m){
 U v=0;
 for(auto x:w){v+=powm((m+1-mul(s,x,m))%m,p,m);if(v>=m)v-=m;}
 return v==(w.size()+p)%m;
}
int main(int argc,char**argv){
 const U lo=argc>1?std::strtoull(argv[1],nullptr,10):3;
 const U hi=argc>2?std::strtoull(argv[2],nullptr,10):1000;
 const U cap=argc>3?std::strtoull(argv[3],nullptr,10):100;
 if(lo<3 || hi<lo || hi>12000 || cap<2 || cap>100 || V(cap)*hi*hi+1>3000000000ULL) return 2;
 U nq=0,np=0,nl=0,nu=0;for(U q=lo|1;q<=hi;q+=2){
  if(!prime(q))continue;
  U n=q*q,M=1;while(2*M<=n)M*=2;
  if(!(6*M<4*n&&4*n<7*M))continue;
  nq++;
  for(U c=2;c<=cap;c+=2){
   U p=c*n+1;if(!prime(p))continue;
   ++np;const U m=p*p,g=gen(p),u=powm(g,p,m),om=powm(powm(g,n,p),p,m);
   U uq=powm(u,q,m),s=uq,rlo=0;
   std::vector<U> w(c,1);for(U i=1;i<c;i++)w[i]=mul(w[i-1],om,m);
   for(U i=1;i<q;i++,s=mul(s,uq,m))if(zero(s,w,p,m)){
      ++nl;rlo=powm(s,c,p);std::printf("lower q=%llu p=%llu c=%llu root=%llu\n",(unsigned long long)q,(unsigned long long)p,(unsigned long long)c,(unsigned long long)rlo);std::fflush(stdout);
      break;
   }
   if(!rlo)continue;
   s=u;for(U j=1;j<n;j++,s=mul(s,u,m))if(j%q && zero(s,w,p,m)){
    ++nu;std::printf("MIXED q=%llu p=%llu c=%llu lower=%llu upper=%llu\n",(unsigned long long)q,(unsigned long long)p,(unsigned long long)c,(unsigned long long)rlo,(unsigned long long)powm(s,c,p));std::fflush(stdout);
    break;
   }
  }
  if(nq%10==0){std::printf("progress q=%llu (%llu,%llu,%llu,%llu)\n",(unsigned long long)q,(unsigned long long)nq,(unsigned long long)np,(unsigned long long)nl,(unsigned long long)nu);std::fflush(stdout);}
 }
 std::printf("DONE (%llu,%llu,%llu,%llu)\n",(unsigned long long)nq,(unsigned long long)np,(unsigned long long)nl,(unsigned long long)nu);
}
