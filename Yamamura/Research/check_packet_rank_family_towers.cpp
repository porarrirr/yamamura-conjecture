// Exact C++17/GMP support bounds for both tower packets of n=9*q^2.
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;
using V=std::vector<U>;
U P;
void trim(V &a){while(!a.empty()&&!a.back())a.pop_back();}
U powm(U a,U b,U p){U r=1;while(b){if(b&1)r=r*a%p;a=a*a%p;b>>=1;}return r;}
V mul(const V&a,const V&b){
 if(a.empty()||b.empty())return {};
 size_t n=a.size()+b.size()-1;V r(n);
 if(std::min(a.size(),b.size())<=10){
  for(size_t i=0;i<a.size();++i)for(size_t j=0;j<b.size();++j)r[i+j]=(r[i+j]+a[i]*b[j])%P;
 }else{
  mpz_class x,y,z;
  mpz_import(x.get_mpz_t(),a.size(),-1,8,0,0,a.data());
  mpz_import(y.get_mpz_t(),b.size(),-1,8,0,0,b.data()); z=x*y;
  size_t sz;
  mpz_export(r.data(),&sz,-1,8,0,0,z.get_mpz_t()); assert(sz<=n);
  for(auto &u:r)u%=P;
 }
 trim(r);return r;
}
V add(V a,const V&b,bool sub=false){
 a.resize(std::max(a.size(),b.size()));
 for(size_t i=0;i<b.size();++i){U v=a[i]+(sub?P-b[i]:b[i]);a[i]=v>=P?v-P:v;}
 trim(a);return a;
}
V cut(V a,size_t n){if(a.size()>n)a.resize(n);trim(a);return a;}
struct Mod{
 V f,inv;size_t d;
 Mod(V g):f(std::move(g)),d(f.size()-1){
  V rev=f;std::reverse(rev.begin(),rev.end());
  inv={powm(rev[0],P-2,P)};
  for(size_t k=2;k<2*d;k*=2){
   V m=mul(cut(rev,k),inv);m=cut(m,k);
   m.resize(k);m[0]=(P+2-m[0])%P;
   for(size_t i=1;i<k;++i)if(m[i])m[i]=P-m[i];
   inv=cut(mul(inv,m),k);
   if(k>=d)break;
  }
 }
 V red(V a)const{
  if(a.size()<=d)return a;
  size_t k=a.size()-d;assert(k<=d);
  V ar=a;std::reverse(ar.begin(),ar.end()); ar.resize(k);
  V q=cut(mul(ar,cut(inv,k)),k); q.resize(k); std::reverse(q.begin(),q.end());
  a=add(std::move(a),mul(q,f),true);
  assert(a.size()<=d);return a;
 }
 V prod(const V&a,const V&b)const{return red(mul(a,b));}
 V power(V a,U n)const{
  V r{1};while(n){if(n&1)r=prod(r,a);n>>=1;if(n)a=prod(a,a);}return r;
 }
 V sum(V z,U n)const{
  V r{1},t{1},h;
  while(n){if(n&1){h=add(h,prod(r,t));r=prod(r,z);}n>>=1;
   if(n){t=add(t,prod(z,t));z=prod(z,z);}
  }return h;
 }
};
size_t gcd_degree(V a,V b){
 // Independent ordinary Euclidean gcd after the fast reduction.
 while(!b.empty()){
  U inv=powm(b.back(),P-2,P);
  for(size_t k=a.size();k>=b.size();--k){
   U c=a[k-1]*inv%P;
   if(c)for(size_t j=0;j<b.size();++j){
    U v=c*b[j]%P;U &x=a[k-b.size()+j];x=x>=v?x-v:x+P-v;
   }
  }
  trim(a);a.swap(b);
 }
 return a.size()-1;
}
int main(int argc,char **argv){
 if(argc!=2)return 2;
 const U q=std::stoull(argv[1]), n=9*q*q;
 // This executable is intentionally restricted to the audited scale.
 assert(q<=1810 && q>3);
 std::vector<bool> pr(n+1,true);
 pr[0]=pr[1]=false;
 for(U i=2;i*i<=n;++i)if(pr[i])for(U j=i*i;j<=n;j+=i)pr[j]=false;
 assert(pr[q]);
 V ds,ord(q,0);
 for(U h=1;h<q;++h)if((q-1)%h==0)ds.push_back(h);
 for(U a=1;a<q;++a)for(U h:ds)if(powm(a,h,q)==1){ord[a]=h;break;}
 int count[2]={0,0};
 for(P=2;P<=n;++P)if(pr[P]){
  U w=1;while(w*P<=n)w*=P;
  U b=n/w;
  if(P==q){
   // Each q-containing packet reduces to a power of X^9-1.
   V f(b);
   for(U i=1;i<=b;++i)f[i-1]=powm(i,P-2,P);
   V t(10);t[0]=P-1;t[9]=1;
   auto d=gcd_degree(f,t);
   if(d)for(int j:{1,2})std::cout<<"candidate "<<j<<" "<<P<<" "<<b<<" 0 "<<d<<"\n";
   continue;
  }
  U h=ord[P%q];
  if(!(h&1)||h>=b)continue;
  U d2 = powm(P%(q*q),h,q*q)==1 ? h : h*q;
  V f(b),recip(b+1);
  f[0]=recip[1]=1;
  for(U i=2;i<=b;++i){
   recip[i]=P-(P/i*recip[P%i])%P;
   f[i-1]=recip[i];
  }
  Mod ctx(f);V X{0,1};X=ctx.red(X);
  V z=ctx.power(X,P%3==2 ? 1 : 9);
  V s=ctx.sum(z,q);
  size_t d=gcd_degree(f,s);
  ++count[0];
  if(d)std::cout<<"candidate 1 "<<P<<" "<<b<<" "<<h<<" "<<d<<"\n";
  if(d2>=b)continue;
  V s2=ctx.sum(ctx.power(z,q),q);
  d=gcd_degree(f,s2);++count[1];
  if(d)std::cout<<"candidate 2 "<<P<<" "<<b<<" "<<d2<<" "<<d<<"\n";
 }
 std::cout<<"counts "<<count[0]<<" "<<count[1]<<std::endl;
}
