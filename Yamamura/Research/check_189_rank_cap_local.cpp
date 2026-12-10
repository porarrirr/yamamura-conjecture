
// Direct above-degree witness check, without loading any integer norm.
// g++ -O3 -std=c++17 check_189_rank_cap_local.cpp -o /tmp/check-189-cap-local
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using U=uint64_t;using W=__uint128_t;using Poly=std::vector<U>;
static void ck(bool b,const char*msg){if(!b)throw std::runtime_error(msg);}
static U powm(U a,U e,U p){U v=1;while(e){if(e&1)v=v*a%p;a=a*a%p;e>>=1;}return v;}
static void trim(Poly&a){while(!a.empty()&&!a.back())a.pop_back();}
static Poly rem(Poly a,const Poly&b,U p){
 ck(!b.empty(),"mod zero");
 const U iv=powm(b.back(),p-2,p);
 while(a.size()>=b.size()){const size_t j=a.size()-b.size();const U t=a.back()*iv%p;
  if(t)for(size_t k=0;k<b.size();k++)a[j+k]=(a[j+k]+p-t*b[k]%p)%p;
  trim(a);
 }return a;
}
static Poly pgcd(Poly a,Poly b,U p){while(!b.empty()){Poly t=rem(std::move(a),b,p);a=std::move(b);b=std::move(t);}
 ck(!a.empty(),"gcd zero");
 const U v=powm(a.back(),p-2,p);for(auto &x:a)x=x*v%p;return a;
}
static Poly divexact(Poly a,const Poly&b,U p){
 ck(a.size()>=b.size()&&b.back()==1,"monic divide");
 Poly q(a.size()-b.size()+1);
 while(a.size()>=b.size()){const size_t j=a.size()-b.size();const U t=a.back();q[j]=t;
  for(size_t k=0;k<b.size();k++)a[j+k]=(a[j+k]+p-t*b[k]%p)%p;
  trim(a);
 }ck(a.empty(),"exact division");return q;
}
static std::vector<U> divisors(U m){std::vector<U>v;for(U i=1;i<=m/i;i++)if(m%i==0){v.push_back(i);if(i!=m/i)v.push_back(m/i);}
 std::sort(v.begin(),v.end());return v;
}
static Poly xn1(U d,U p){Poly v(d+1);v[0]=p-1;v[d]=1;return v;}
int main(int argc,char**argv){
 ck(argc==3,"n p");
 const U n=std::stoull(argv[1]),p=std::stoull(argv[2]);
 ck(189<=n&&n<=234365481&&p>n&&p<=4000000000&&p%189==1,"scope");
 for(U q=2;q<=p/q;q++)ck(p%q!=0,"p is prime");
 U m=n;
 for(U q:{3,7})while(m%q==0)m/=q;
 ck(m==1,"rad n condition");
 const U L=std::gcd(n,p-1);ck(L<=20000,"finite-polynomial replay bound");
 std::vector<uint32_t> inv(n+1);inv[1]=1;
 for(U i=2;i<=n;i++)inv[i]=p-(p/i)*inv[p%i]%p;
 U z=0;
 for(U f:divisors(n/L)){
  Poly mask(L,1); // G_L, so removes y=1 from the outset.
  for(U r=0;r<f&&mask.size()>1;r++){
   Poly b(L);
   for(U j=r;j<=n;j+=f){
    const size_t k=(j/f)%L;
    b[k]=(b[k]+(j?inv[j]:1U))%p;
   }
   trim(b);mask=pgcd(std::move(mask),std::move(b),p);
  }
  for(U q:{3,7})if(f%q==0&&mask.size()>1)mask=divexact(mask,pgcd(mask,xn1(L/q,p),p),p);
  std::cout<<"f="<<f<<" surviving mask degree "<<mask.size()-1<<std::endl;
  if(mask.size()>1){
   ck(!z&&f==1&&mask.size()==2,"not a single linear orbit");
   z=(p-mask[0])%p;
  }
 }
 ck(z&&powm(z,189,p)==1&&powm(z,63,p)!=1&&powm(z,27,p)!=1,"single root of exact order 189");
 using std::cout;cout<<"root "<<z<<" L "<<L<<std::endl;
 const U p2=p*p;
 U H=0;
 // Lift inverse(k) from F_p to Z/p² and evaluate the same harmonic value.
 for(U k=n;k>0;k--){
  const U u=inv[k],prod=U(W(u)*k%p2);
  const U term=U(W(u)*((W(2)+p2-prod)%p2)%p2);
  H=U(W(z)*((W(H)+term)%p2)%p2);
 }
 H=(W(H)+1)%p2;
 ck(H%p==0&&H!=0,"not exact depth one");
 cout<<"F_n(z)/p mod p "<<H/p<<std::endl;
 const int J[]={1,2,4,8,16,31,32,47,55,59,61,62};
 U e=0;for(int j:J)e=(e+powm(z,3*j,p))%p;
 const U beta=(p-2)*((e+3)%p)%p;
 const U leg=powm(beta,(p-1)/2,p);
 cout<<"eta "<<e<<" beta Legendre "<<(leg==p-1?-1:static_cast<int64_t>(leg))<<std::endl;
}
