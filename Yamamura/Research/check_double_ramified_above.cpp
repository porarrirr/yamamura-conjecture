// Exact native replay of below-degree sign accounting at n=(37*73)^2.
// The base finite-field remainder code is adapted from PR #532;
// this replay uses the original 37^2 or 73^2 exponent (no LTE cap).
// g++ -O3 -std=c++17 check_double_ramified_above.cpp -o /tmp/check-double-ramified
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using W=__uint128_t; using U=uint64_t;using V=std::vector<U>;
static void ck(bool v,const char*s){if(!v)throw std::runtime_error(s);}
static U mp(U a,U e,U p){U v=1;while(e){if(e&1)v=W(v)*a%p;a=W(a)*a%p;e>>=1;}return v;}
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
 const U K=N; // independent exact exponent; do not use an LTE cap.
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

static U dig(U n,U p,U pe,U N,U z){
 const U T=p*p;
 const U w=(mp(z,N,T)+T-1)%T;
 ck(w%p==0&&(N%p)!=0&&z%p!=1,"unramified nonidentity root");
 const U diff=(N%p)*mp(z,N-1,p)%p;
 const U index=w/p*mp(diff,p-2,p)%p;
 const U lifted=(z+T-p*index)%T;
 ck(mp(lifted,N,T)==1,"Hensel lift");
 V iv(p);iv[1]=1;for(U i=2;i<p;i++)iv[i]=p-(p/i)*iv[p%i]%p;
 auto eval=[&](U x){
  U ans=0,z=1;
  for(U j=1;j<=n/pe;j++){z=W(z)*mp(x,pe,T)%T;const U v=iv[j%p];
    const U b=W(v)*(2*T+2-W(j)*v%T)%T; ck(W(j)*b%T==1,"leading inverse");
    ans=(ans+W(z)*b)%T;
  }
  U pn=pe/p;z=1;U step=mp(x,pn,p),second=0;
  for(U j=1;j<=n/pn;j++){z=z*step%p;if(j%p)second=(second+z*iv[j%p])%p;}
  return (ans+p*second)%T;
 };
 const U a=eval(z),b=eval(lifted);
 ck(a==b&&a%p==0&&a/p!=0,"stationary exact depth one");
 return a/p;
}
int main(int argc,char**argv){
 const bool control = argc==2&&std::string(argv[1])=="--control";
 const bool second = argc==2&&std::string(argv[1])=="--second";
 ck(argc==1||control||second,"optional --control or --second");
 const U A=second?53:37,B=second?97:(control?137:73),n=A*A*B*B,hi=n/2;
 std::vector<uint8_t> a(hi+1,1);a[0]=a[1]=0;
 for(U p=2;p<=hi/p;p++)if(a[p])for(U j=p*p;j<=hi;j+=p)a[j]=0;
 for(const U q:{A,B}){
  const U r=A*B/q,N=r*r;U c=0;V hits,digits,roots;U odd=r-1;while(odd%2==0)odd/=2;
  for(U p=3;p<=hi;p+=2)if(a[p]&&p!=q&&p!=r&&mp(p,(q-1)/2,q)==q-1&&mp(p,odd,r)==1){
   c++;
   U pe=p;while(pe<=n/p)pe*=p;
   const U m=n/pe;
   const auto g=mask(N,m,p);
   if(g.size()>1){
    V rr;
    if(g.size()==2)rr.push_back((p-g[0])%p);
    else {
     ck(control&&q==137&&p==149&&g==V{127,67,1},"only expected quadratic control");
     for(U z=0;z<p;z++)if((z*z+67*z+127)%p==0)rr.push_back(z);
     ck(rr==V{33,49},"two distinct order-37 roots");
    }
    for(const U z:rr){
     ck(mp(z,N,p)==1&&z!=1,"exact nonidentity order divides N");
     hits.push_back(p);roots.push_back(z);digits.push_back(dig(n,p,pe,N,z));
    }
   }
  }
  if(second){
   ck(q==53?(c==13495&&hits.empty()):
      (c==107654&&hits==V{107,6361,2782183,5952007}&&digits==V{28,2640,1732063,5830400}),"second anchor census and digits");
  }else if(control){
   ck(q==37?(c==52455&&hits==V{391273}&&digits==V{343107}):
      (c==105164&&hits==V{149,149,5477}&&digits==V{125,37,1704}),"control census and digits");
  }else{
   ck(q==37?(c==16376&&hits==V{439,1753}&&digits==V{67,1005}):
      (c==32606&&hits==V{17761,30119}&&digits==V{17646,17200}),"anchor census and digits");
  }
  std::cout<<"q="<<q<<" eligible p<=n/2: "<<c<<" stations:";
  for(U i=0;i<hits.size();i++)std::cout<<" ("<<hits[i]<<","<<roots[i]<<","<<digits[i]<<")";
  std::cout<<std::endl;
 }
}
