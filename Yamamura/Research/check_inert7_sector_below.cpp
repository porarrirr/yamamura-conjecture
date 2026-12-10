
// Exact below-degree support screen for the q=7 inert, 3-primary sector.
// g++ -O3 -std=c++17 check_inert7_sector_below.cpp -o /tmp/check-inert7-below
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U=uint64_t;using V=std::vector<U>;
static void ck(bool v,const char*s){if(!v)throw std::runtime_error(s);}
static U mp(U a,U e,U p){U v=1;while(e){if(e&1)v=v*a%p;a=a*a%p;e>>=1;}return v;}
static void trim(V&a){while(!a.empty()&&!a.back())a.pop_back();}
static V rem(V a,const V&b,U p){
 ck(!b.empty(),"nonzero divisor");const U inv=mp(b.back(),p-2,p);
 while(a.size()>=b.size()){
  const U x=a.back()*inv%p;const size_t j=a.size()-b.size();
  if(x)for(size_t k=0;k<b.size();k++){const U y=x*b[k]%p;a[k+j]=(a[k+j]>=y?a[k+j]-y:a[k+j]+p-y);}
  trim(a);
 }return a;
}
static V gcd(V a,V b,U p){while(!b.empty()){V c=rem(std::move(a),b,p);a=std::move(b);b=std::move(c);}
 const U v=mp(a.back(),p-2,p);for(auto&x:a)x=x*v%p;return a;}
static V mul(const V&a,const V&b,U p){
 if(a.empty()||b.empty())return {};
 // n<=26040609, p<=n/2. In the powering branch m<=sqrt(n)+1,
 // so each unreduced convolution coefficient fits in uint64_t.
 V r(a.size()+b.size()-1);
 for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)r[i+j]+=a[i]*b[j];
 for(auto&x:r)x%=p;trim(r);return r;
}
static V mask(U N,U m,U p){
 if(m<=1)return {1};
 if(m==2)return mp(p-2,N,p)==1?V{2,1}:V{1};
 U v=p-1,K=1;
 while(v%3==0){v/=3;K*=3;}
 for(U i=m-1;i>=3;i/=3)K*=3;
 K=std::min(K,N);
 V H(std::min(K,m)),iv(m+1);iv[1]=1;
 for(U j=1;j<=m;j++){
  if(j>1)iv[j]=p-(p/j)*iv[p%j]%p;
  H[(j-1)%K]=(H[(j-1)%K]+iv[j])%p;
 }
 trim(H);V g;
 if(K<=m){V T(K+1);T[0]=p-1;T[K]=1;g=gcd(std::move(T),std::move(H),p);}
 else{
  V u={0,1},r={1};for(U e=K;e;e>>=1){if(e&1)r=rem(mul(r,u,p),H,p);if(e>1)u=rem(mul(u,u,p),H,p);}
  if(r.empty())r.resize(1);r[0]=(r[0]+p-1)%p;trim(r);g=gcd(std::move(H),std::move(r),p);
 }
 U at1=0;for(auto x:g)at1=(at1+x)%p;
 if(!at1){
  V f(g.size()-1);U c=g.back();
  for(size_t j=f.size();j>0;--j){f[j-1]=c;c=(g[j-1]+c)%p;}
  ck(!c,"remove identity root");g=std::move(f);
 }
 return g;
}
int main(int argc,char**argv){
 const U n=argc>1?std::stoull(argv[1]):1750329,N=argc>2?std::stoull(argv[2]):729,cap=argc>3?std::stoull(argv[3]):6000;
 ck(n<=26040609&&n%N==0,"tested degree range");
 const U hi=n/2;
 std::vector<uint8_t>a(hi+1,1);a[0]=a[1]=0;
 for(U p=2;p<=hi/p;p++)if(a[p])for(U j=p*p;j<=hi;j+=p)a[j]=0;
 U cnt=0,skip=0,hit=0;
 for(U p=13;p<=hi;p+=6)if(a[p]&&(p%7==3||p%7==5||p%7==6)){
  U pe=p,e=1;while(pe<=n/p){pe*=p;e++;}
  const U m=n/pe;
  if(m>cap){skip++;continue;}cnt++;
  const auto g=mask(N,m,p);
  if(g.size()>1){
   hit++;std::cout<<"p="<<p<<" e="<<e<<" m="<<m<<" mask";
   for(auto x:g)std::cout<<" "<<x;std::cout<<std::endl;
  }
 }
 std::cout<<"n="<<n<<" covered="<<cnt<<" skipped="<<skip<<" stations="<<hit<<std::endl;
}
