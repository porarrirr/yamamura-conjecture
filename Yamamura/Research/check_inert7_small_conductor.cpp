// Exact norm and upper-only residue support of the ninth cyclotomic factor.
// g++ -O3 -std=c++17 -pthread check_inert7_conductor9.cpp -lgmpxx -lgmp -o /tmp/check-c9
#include <gmpxx.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using Z=mpz_class;
using U=uint64_t;
using W=__uint128_t;
using V=std::vector<Z>;
static auto start=std::chrono::steady_clock::now();
static void ck(bool b,const char*s){if(!b)throw std::runtime_error(s);}
static void log(const std::string&s,U v){std::cout<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<" "<<s<<" "<<v<<std::endl;}
static U bits(const Z&x){return x==0?0:mpz_sizeinbase(x.get_mpz_t(),2);}
static Z gcd(const Z&a,const Z&b){Z r;mpz_gcd(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return r;}
static Z product(V a){
 while(a.size()>1){for(size_t i=0;i<a.size()/2;i++)a[i]=a[2*i]*a[2*i+1];
 if(a.size()%2)a[a.size()/2]=a.back();a.resize((a.size()+1)/2);}
 return a.empty()?Z(1):std::move(a[0]);
}
static Z denominator(U n){
 std::vector<uint8_t>s(n+1,1);s[0]=s[1]=0;
 for(U p=2;p<=n/p;p++)if(s[p])for(U j=p*p;j<=n;j+=p)s[j]=0;
 V a;for(U p=2;p<=n;p++)if(s[p]){U t=p;while(t<=n/p)t*=p;a.emplace_back(t);}
 return product(std::move(a));
}
static mpq_class harmonic(U r,U l,U h){
 if(h-l<=16){mpq_class z=0;for(U j=l;j<h;j++)z+=mpq_class(1,r+9*j);return z;}
 const U m=l+(h-l)/2;return harmonic(r,l,m)+harmonic(r,m,h);
}
struct E{Z x,y;};
static E operator+(const E&a,const E&b){return {a.x+b.x,a.y+b.y};}
static E operator*(const E&a,const E&b){const Z t=a.y*b.y;return {a.x*b.x-t,a.x*b.y+a.y*b.x-t};}
static E y(const E&a){return {-a.y,a.x-a.y};}
static E cube(const E&a){return a*a*a;}
static U power(U a,U e,U p){U v=1;for(;e;e>>=1){if(e&1)v=W(v)*a%p;a=W(a)*a%p;}return v;}
static U norm_mod(const V&a,U p){
 using F=std::vector<U>;
 F x(9);for(U i=0;i<9;i++)x[i]=mpz_fdiv_ui(a[i].get_mpz_t(),p);
 std::vector<F>M(6,F(6));
 for(U j=0;j<6;j++){
  F v(14);for(U i=0;i<9;i++)v[i+j]=x[i];
  for(U i=14;i-- >6;){v[i-3]=(v[i-3]+p-v[i])%p;v[i-6]=(v[i-6]+p-v[i])%p;}
  for(U i=0;i<6;i++)M[i][j]=v[i];
 }
 U r=1;for(U i=0;i<6;i++){
  U k=i;while(k<6&&!M[k][i])k++;if(k==6)return 0;
  if(k!=i){std::swap(M[k],M[i]);r=(p-r)%p;}
  r=W(r)*M[i][i]%p;const U iv=power(M[i][i],p-2,p);
  for(U j=i+1;j<6;j++){const U q=W(M[j][i])*iv%p;for(U l=i;l<6;l++)M[j][l]=(M[j][l]+p-W(q)*M[i][l]%p)%p;}
 }return r;
}
static Z clear_low(Z z,const Z&D){
 for(Z g=gcd(z,D);g!=1;g=gcd(z,D)){ck(g>1,"nontrivial gcd");mpz_divexact(z.get_mpz_t(),z.get_mpz_t(),g.get_mpz_t());}
 return z;
}
static U sign7(const Z&z){return power(mpz_fdiv_ui(z.get_mpz_t(),7),3,7);}
static Z build(U n,const std::string&path){
 const Z D=denominator(n);log("D bits",bits(D));V a(9);std::vector<std::thread> ts;
 for(U r=1;r<=9;r++)ts.emplace_back([&,r]{
  const mpq_class h=n>=r?harmonic(r,0,(n-r)/9+1):mpq_class(0);
  ck(mpz_divisible_p(D.get_mpz_t(),h.get_den_mpz_t()),"division");
  Z q;mpz_divexact(q.get_mpz_t(),D.get_mpz_t(),h.get_den_mpz_t());a[r%9]=q*h.get_num();
 });
 for(auto&t:ts)t.join();
 a[0]+=D;
 const auto coord=[&](U r){return E{a[r]-a[r+6],a[r+3]-a[r+6]};};
 const E u=coord(0),v=coord(1),w=coord(2),t=y(u*v*w);
 const E s=cube(u)+y(cube(v))+y(y(cube(w)))+E{-3*t.x,-3*t.y};
 const Z R=s.x*s.x-s.x*s.y+s.y*s.y;ck(R>0,"positive integer norm");log("R9 bits",bits(R));
 for(U p:{7,11,19,73,223,257,1019,1031})ck(mpz_fdiv_ui(R.get_mpz_t(),p)==norm_mod(a,p),"independent full degree-six determinant");
 if(n==1750329){
  ck(sign7(R)==1&&mpz_divisible_ui_p(R.get_mpz_t(),73),"actual full sign and lower support");
  const Z t=clear_low(R,D);
  ck(gcd(t,D)==1&&sign7(t)==6,"upper-only inert sign is negative");
  log("R9 upper-only norm bits",bits(t));
  Z lower;mpz_divexact(lower.get_mpz_t(),R.get_mpz_t(),t.get_mpz_t());
  ck(bits(lower)<64&&lower==Z(73)*30529*233713,"exact stripped lower factor");
  U a=lower.get_ui();std::cout<<"removed lower factors";
  for(U p=2;p<=a/p;p++)if(a%p==0){U v=0;while(a%p==0){a/=p;v++;}std::cout<<" "<<p<<"^"<<v;}
  if(a>1)std::cout<<" "<<a<<"^1";std::cout<<std::endl;
  if(!path.empty()){
   FILE*f=fopen(path.c_str(),"wb");ck(f&&mpz_out_raw(f,t.get_mpz_t())>0&&!fclose(f),"save exact upper cofactor");
  }
 }
 return R;
}
static std::vector<U> primes(U lo,U hi){
 ck(lo<=hi&&hi<=4000000000ULL,"sieve range");
 U lim=1;while((lim+1)*(lim+1)<=hi)lim++;
 std::vector<bool> S(lim+1,true),seg(hi-lo+1,true);S[0]=S[1]=false;
 for(U i=2;i<=lim;i++)if(S[i]){
  if(i<=lim/i)for(U j=i*i;j<=lim;j+=i)S[j]=false;
  for(U j=std::max(i*i,(lo+i-1)/i*i);j<=hi;j+=i)seg[j-lo]=false;
 }
 std::vector<U> out;for(U p=lo+((4-lo%3)%3);p<=hi;p+=3)if(seg[p-lo]&&(p%7==3||p%7==5||p%7==6))out.push_back(p);
 return out;
}
static Z r3_stage1(const std::string& path,const std::string& safe){
 constexpr U n=26040609;
 FILE*f=fopen(path.c_str(),"rb");unsigned nn=0,stage=0,count=0;
 ck(f&&fscanf(f,"YAMA1 %u %u %u",&nn,&stage,&count)==3&&fgetc(f)=='\n'&&nn==n&&stage==1&&count==189,"exact #525 stage-1 header");
 V a(3);for(U j=0;j<189;j++){Z x;ck(mpz_inp_raw(x.get_mpz_t(),f)>0,"stage coordinate");a[j%3]+=x;}
 ck(fgetc(f)==EOF&&!fclose(f),"read all coefficients");
 const Z x=a[0]-a[2],y=a[1]-a[2],R=x*x-x*y+y*y;
 ck(R>0&&sign7(R)==6,"exact third-conductor sign");log("R3 bits",bits(R));
 for(U p:{7,11,19,73,223,257,1019,1031,26479}){
  const U z=mpz_fdiv_ui(x.get_mpz_t(),p),w=mpz_fdiv_ui(y.get_mpz_t(),p);
  const U det=(W(z)*(z+p-w)+W(w)*w)%p;
  ck(det==mpz_fdiv_ui(R.get_mpz_t(),p),"R3 independent determinant");
 }
 for(U p:{19,26479}){Z v,pz=p;const U t=mpz_remove(v.get_mpz_t(),R.get_mpz_t(),pz.get_mpz_t());ck(t%2==1,"odd lower control");log("lower valuation at "+std::to_string(p),t);}
 const Z D=denominator(n);log("D bits",bits(D));
 for(const U p:{26040613,26040629,26040631}){
  ck(p>n,"independent range");for(U i=2;i<=p/i;i++)ck(p%i!=0,"independent control prime");
  std::vector<uint32_t> inv(n+1);inv[1]=1;
  U c[3]={1,0,0};
  for(U i=1;i<=n;i++){if(i>1)inv[i]=p-(p/i)*inv[p%i]%p;c[i%3]+=inv[i];if(c[i%3]>=p)c[i%3]-=p;}
  const U a0=(c[0]+p-c[2])%p,a1=(c[1]+p-c[2])%p,dm=mpz_fdiv_ui(D.get_mpz_t(),p);
  const U nnorm=(W(a0)*(a0+p-a1)+W(a1)*a1)%p;
  ck(W(nnorm)*dm%p*dm%p==mpz_fdiv_ui(R.get_mpz_t(),p),"direct independent original-degree folded norm");
  log("independent above-degree residue",p);
 }
 const Z t=clear_low(R,D);
 ck(gcd(t,D)==1&&sign7(t)==6,"R3 upper-only inert sign");log("R3 upper-only norm bits",bits(t));
 FILE*g=fopen(safe.c_str(),"wb");ck(g&&mpz_out_raw(g,t.get_mpz_t())>0&&!fclose(g),"save R3 upper cofactor");return t;
}
int main(int argc,char**argv){
 if(argc==4&&std::string(argv[1])=="--stage1-r3"){(void)r3_stage1(argv[2],argv[3]);return 0;}

 if(argc==5&&(std::string(argv[1])=="--pool"||std::string(argv[1])=="--pool-r3")){
  const bool third=std::string(argv[1])=="--pool-r3";
  FILE*f=fopen(argv[2],"rb");Z R;ck(f&&mpz_inp_raw(R.get_mpz_t(),f)>0&&fgetc(f)==EOF&&!fclose(f),"read upper cofactor");
  const U lo=std::stoull(argv[3]),hi=std::stoull(argv[4]);
  ck(lo>(third?26040609:1750329),"upper-only threshold");
  const auto ps=primes(lo,hi);log("eligible primes",ps.size());
  V a;for(auto p:ps)a.emplace_back(p);
  const Z M=product(std::move(a));
  Z G=gcd(R,M);log("support gcd bits",bits(G));
  U count=0;for(auto p:ps)if(mpz_divisible_ui_p(G.get_mpz_t(),p)){
   mpz_divexact_ui(G.get_mpz_t(),G.get_mpz_t(),p);
   Z x=R,Y=p;const U val=mpz_remove(x.get_mpz_t(),R.get_mpz_t(),Y.get_mpz_t());
   std::cout<<"candidate "<<p<<" component valuation "<<val<<std::endl;count++;
  }
  ck(G==1,"fully extracted pool gcd");log("candidate count",count);return 0;
 }
 const U n=argc>=2?std::stoull(argv[1]):1750329;
 ck(n>=9&&n%9==0&&n<=1750329,"actual degree range");
 (void)build(n,argc>=3?argv[2]:"");
}
