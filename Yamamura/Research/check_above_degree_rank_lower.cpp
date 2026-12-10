// Exact C++17/GMP gcds for the lower conductor packet at n=9*1709^2.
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
 const U n=26286129,q=1709,B=5127;
 int lim=argc>1?std::stoi(argv[1]):int(n);
 std::vector<bool> pr(lim+1,true);
 pr[0]=pr[1]=false;for(int i=2;i*i<=lim;++i)if(pr[i])for(int j=i*i;j<=lim;j+=i)pr[j]=false;
 V ord(q,0);for(U a=1;a<q;++a)for(U h:{1,2,4,7,14,28,61,122,244,427,854,1708})if(powm(a,h,q)==1){ord[a]=h;break;}
 int count=0,singular=0;
 for(P=B+1;P<=U(lim);++P)if(pr[P]){
  U b=n/P,h=ord[P%q];
  if(!(h&1)||h>=b)continue;
  // Keep only the sector linked to the upper angular probe, if requested.
  if(argc>2 && powm(P%227,113,227)!=226)continue;
  V f(b);f[0]=1;V recip(b+1);
  recip[1]=1;for(U i=2;i<=b;++i)recip[i]=P-(P/i*recip[P%i])%P;
  for(U i=2;i<=b;++i)f[i-1]=recip[i];
  Mod ctx(f);V X{0,1};X=ctx.red(X);
  V s=ctx.sum(ctx.power(X,P%3==1 ? 9 : 1),q);
  size_t d=gcd_degree(f,s);
  ++count;
  if(d){++singular;std::cout<<"singular "<<P<<" "<<b<<" "<<h<<" "<<d<<std::endl;}
 }
 std::cout<<"exact lower candidate gcds "<<count<<" singular "<<singular<<std::endl;
}
