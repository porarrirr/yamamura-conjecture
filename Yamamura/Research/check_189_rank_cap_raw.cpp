
// Independent exact (direct split-residue products) check of the E coordinates.
// Compile: g++ -O3 -std=c++17 check_189_rank_cap_raw.cpp -lgmpxx -lgmp -o /tmp/check-189-cap-raw
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using U=uint64_t;using Z=mpz_class;
static void ck(bool b,const char*msg){if(!b)throw std::runtime_error(msg);}
static U powm(U a,U e,U p){U v=1;while(e){if(e&1)v=v*a%p;a=a*a%p;e>>=1;}return v;}
static std::vector<unsigned> primes(unsigned h){
 std::vector<uint8_t>s(h+1,1);s[0]=s[1]=0;
 for(unsigned i=2;i<=h/i;i++)if(s[i]) for(unsigned j=i*i;j<=h;j+=i)s[j]=0;
 std::vector<unsigned>v;for(unsigned i=2;i<=h;i++)if(s[i])v.push_back(i);return v;
}
static void verify(unsigned n,U p,const Z&a,const Z&b,const Z&c,const std::vector<unsigned>&ps){
 U z=0;for(U g=2;!z;g++){
  const U t=powm(g,(p-1)/189,p);
  if(t&&powm(t,63,p)!=1&&powm(t,27,p)!=1)z=t;
 }ck(powm(z,189,p)==1,"order 189");
 std::vector<unsigned> inv(n+1);
 U A[189]={};A[0]=1;inv[1]=1;
 for(unsigned i=1;i<=n;i++){
  if(i>1)inv[i]=p-((p/i)*inv[p%i]%p);
  A[i%189]=(A[i%189]+inv[i])%p;
 }
 U D=1;for(U q:ps){U t=q;while(t<=n/q)t*=q;D=D*t%p;}
 const U scale=powm(18,3,p)*powm(D,36,p)%p;
 std::map<U,U> lab;std::map<U,unsigned> cnt;
 const int J[]={1,2,4,8,16,31,32,47,55,59,61,62};
 for(unsigned j=1;j<189;j++)if(j%3&&j%7){
  U x=powm(z,j,p),y=0,e=0;
  for(int k=188;k>=0;k--)y=(y*x+A[k])%p;
  for(int k:J)e=(e+powm(x,3*k,p))%p;
  auto [it,f]=lab.emplace(e,1);it->second=it->second*y%p;
  ++cnt[e];
 }
 ck(lab.size()==3,"three split labels");
 const U ar=mpz_fdiv_ui(a.get_mpz_t(),p),br=mpz_fdiv_ui(b.get_mpz_t(),p),cr=mpz_fdiv_ui(c.get_mpz_t(),p);
 for(auto [r,y]:lab){
  ck(cnt[r]==36,"36 points per label");
  ck((((cr*r+br)%p*r+ar)%p)==scale*y%p,"independent split-label product");
 }
 std::cout<<"split-label check "<<p<<" PASS"<<std::endl;
}
static Z gcd(const Z&a,const Z&b){Z z;mpz_gcd(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return z;}
static Z norm(const Z&a,const Z&b,const Z&c){
 const Z A=(a+21*c)*(a+21*c)-b*(21*b+28*c),B=28*c*c-a*b,C=b*b-c*(a+21*c);
 return a*A+28*c*B+28*b*C;
}
static Z product(std::vector<Z> a){
 while(a.size()>1){for(size_t j=0;j<a.size()/2;j++)a[j]=a[2*j]*a[2*j+1];if(a.size()%2)a[a.size()/2]=a.back();a.resize((a.size()+1)/2);}
 return a.empty()?Z(1):std::move(a[0]);
}
static void scan(const Z&R,U L,U H){
 ck(L>=190&&L<=H&&H<=4000000000ULL,"scan bounds");
 const auto small=primes(std::sqrt(H)+1);U found=0,count=0;
 std::vector<U> pool;std::vector<Z> blockProducts;
 const auto t=std::chrono::steady_clock::now();
 for(U l=L;l<=H;l+=20000000){
  const U h=std::min(H,l+19999999),first=l+(190-l%189)%189;
  if(first>h)continue;
  std::vector<uint8_t>s((h-first)/189+1,1);
  for(U p:small){
   if(p*p>h)break;
   if(p==3||p==7)continue;
   // Solve first+189j=0 mod p.
   U j=(p-first%p)%p*powm(189%p,p-2,p)%p;
   if(first+189*j<p*p){const U q=189*p;j+=((p*p-(first+189*j)+q-1)/q)*p;}
   for(;j<s.size();j+=p)s[j]=0;
  }
  std::vector<U>ps;std::vector<Z>v;for(U i=0;i<s.size();i++)if(s[i]){ps.push_back(first+189*i);v.emplace_back(first+189*i);}
  count+=ps.size();
  pool.insert(pool.end(),ps.begin(),ps.end());blockProducts.push_back(product(std::move(v)));
  if(blockProducts.size()%10==0||h==H)std::cout<<"pool through "<<h<<" primes "<<count<<std::endl;
 }
 const Z M=product(std::move(blockProducts));
 Z g=gcd(R,M);
 if(g>1){for(U p:pool)if(mpz_divisible_ui_p(g.get_mpz_t(),p)){
   found++;std::cout<<"HIT "<<p<<std::endl;g/=p;
 }ck(g==1,"prime pool gcd support");}
 std::cout<<"scan through "<<H<<" primes "<<count<<" hits "<<found<<" seconds "
   <<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<std::endl;
}
int main(int argc,char**argv){
 ck(argc==3||argc==5,"args n raw [scan-low scan-high]");
 const unsigned n=std::stoul(argv[1]);
 ck(n>=189&&n<=234365481,"degree range");
 FILE*f=fopen(argv[2],"rb");ck(f!=nullptr,"input");
 Z a,b,c;for(Z*x:{&a,&b,&c})ck(mpz_inp_raw(x->get_mpz_t(),f)>0,"raw coordinate");
 ck(fgetc(f)==EOF&&!fclose(f),"raw trailing content");
 const auto ps=primes(n);
 U p=n+(190-n%189)%189;if(p<=n)p+=189;
 for(int checks=0;checks<3;p+=189){
  bool ok=true;for(U q:ps){if(q*q>p)break;if(p%q==0){ok=false;break;}}
  if(ok){verify(n,p,a,b,c,ps);++checks;}
 }
 if(argc==5){
  const U low=std::stoull(argv[3]),high=std::stoull(argv[4]);ck(low>n,"prime pool above degree");
  const Z R=norm(a,b,c);ck(R>0,"real norm positive");
  std::cout<<"norm bits "<<mpz_sizeinbase(R.get_mpz_t(),2)<<std::endl;scan(R,low,high);
 }
}
