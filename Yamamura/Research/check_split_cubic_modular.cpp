// Exact folding helpers adapted from PR #550; modular cubic descent below.
#include <gmpxx.h>
#include <algorithm>
#include <atomic>
#include <string>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <thread>
#include <vector>

using Z = mpz_class;
using Q = mpq_class;
using U = unsigned long;
using V = std::vector<Z>;

static void check(bool ok, const char* message) {
  if (!ok) throw std::runtime_error(message);
}

static Z gcd(const Z& a, const Z& b) {
  Z c;
  mpz_gcd(c.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return c;
}

static Z product(V v) {
  if (v.empty()) return 1;
  while (v.size() > 1) {
    for (size_t i = 0; i < v.size()/2; ++i) v[i] = v[2*i] * v[2*i+1];
    if (v.size()%2) v[v.size()/2] = std::move(v.back());
    v.resize((v.size()+1)/2);
  }
  return std::move(v.front());
}

static Z denominator(U n) {
  std::vector<bool> sieve(n+1, true);
  V factors;
  for (U p=2; p<=n; ++p) if (sieve[p]) {
    if (p<=n/p) for (U j=p*p; j<=n; j+=p) sieve[j]=false;
    U u=p;
    while (u<=n/p) u*=p;
    factors.emplace_back(u);
  }
  return product(std::move(factors));
}

static Q harmonic(U r, U d, U lo, U hi) {
  if (hi-lo<=12) {
    Q u=0;
    for (U i=lo; i<hi; ++i) u += Q(1, r+i*d);
    return u;
  }
  const U mid=(lo+hi)/2;
  Q a=harmonic(r,d,lo,mid), b=harmonic(r,d,mid,hi);
  a+=b;
  return a;
}

static V fold(U n, U d, U constant, const Z& D) {
  V a(d);
  std::vector<std::thread> jobs;
  std::atomic<U> next{1};
  for (U worker=0; worker<std::min(12UL,d); ++worker) jobs.emplace_back([&] {
    for (U r=next++; r<=d; r=next++) {
    const Q h=harmonic(r,d,0,r<=n?(n-r)/d+1:0);
    check(mpz_divisible_p(D.get_mpz_t(), h.get_den_mpz_t()),"LCM division");
    Z u;
    mpz_divexact(u.get_mpz_t(),D.get_mpz_t(),h.get_den_mpz_t());
    a[r%d]=u*h.get_num();
    }
  });
  for (auto& job:jobs) job.join();
  a[0]+=constant*D;
  return a;
}


#include <chrono>
#include <array>

static Z reduce(Z x,const Z& U0){
  mpz_fdiv_r(x.get_mpz_t(),x.get_mpz_t(),U0.get_mpz_t());
  return x;
}
static V readraw(const char* path,U &n,U &d){
  FILE*f=std::fopen(path,"rb");
  check(f && std::fscanf(f,"YAMARAM %lu %lu",&n,&d)==2 && std::fgetc(f)=='\n',"read fold header");
  check(n && d>=3 && n%d==0 && d<=1000000,"fold indices");
  V a(d);
  for(auto &v:a)check(mpz_inp_raw(v.get_mpz_t(),f)>0,"read fold coefficient");
  check(std::fgetc(f)==EOF,"trailing fold data"); std::fclose(f);
  return a;
}
static Z readone(const char* path){
  FILE*f=std::fopen(path,"rb");
  Z z;
  check(f && mpz_inp_raw(z.get_mpz_t(),f)>0 && std::fgetc(f)==EOF,"read cofactor");
  std::fclose(f); return z;
}
static U power(U a,U e,U p){
  U z=1;
  for(;e;e>>=1,a=a*a%p)if(e&1)z=z*a%p;
  return z;
}
static bool prime(U p){
  if(p<2)return false;
  for(U i=2;i<=p/i;i++)if(p%i==0)return false;
  return true;
}
static Z canonical(const V& a,const Z& U0){
  V c(3);
  for(U j=0;j<a.size();j++)c[j%3]+=a[j];
  Z A=c[0]-c[2], B=c[1]-c[2], z;
  check(mpz_invert(z.get_mpz_t(),B.get_mpz_t(),U0.get_mpz_t()),"R3 slope invertible");
  z=reduce(-A*z,U0);
  check(reduce(z*z+z+1,U0)==0 && gcd(2*z+1,U0)==1,"simple cube root");
  return z;
}

struct Ring{
  const Z &U0, &z;
  V shift(V a,unsigned e)const{
    for(unsigned l=0;l<e;l++){
      Z c=reduce(a.back()*z,U0);
      for(size_t i=a.size()-1;i>0;i--)a[i]=std::move(a[i-1]);
      a[0]=std::move(c);
    }
    return a;
  }
  V mul(const V&a,const V&b,bool packed=true)const{
    const U d=a.size();
    check(d==b.size()&&d>0,"ring width");
    if(d==1)return {reduce(a[0]*b[0],U0)};
    V c(2*d-1);
    if(packed){
      U ma=0,mb=0,extra=3;
      for(U i=0;i<d;i++){
        ma=std::max<U>(ma,mpz_sizeinbase(a[i].get_mpz_t(),2));
        mb=std::max<U>(mb,mpz_sizeinbase(b[i].get_mpz_t(),2));
      }
      for(U e=d;e;e>>=1)extra++;
      const U W=ma+mb+extra;
      auto pack=[&](const V&v){
        Z r=0;
        for(U j=d;j-->0;){mpz_mul_2exp(r.get_mpz_t(),r.get_mpz_t(),W);r+=v[j];}
        return r;
      };
      const Z A=pack(a);
      Z r=a.data()==b.data()?A*A:A*pack(b), base;
      mpz_setbit(base.get_mpz_t(),W);
      for(Z &m:c){
        mpz_fdiv_r_2exp(m.get_mpz_t(),r.get_mpz_t(),W);
        if(mpz_tstbit(m.get_mpz_t(),W-1))m-=base;
        r-=m;
        mpz_tdiv_q_2exp(r.get_mpz_t(),r.get_mpz_t(),W);
      }
      check(r==0,"packed convolution terminal carry");
    }else{
      for(U i=0;i<d;i++)for(U j=0;j<d;j++)c[i+j]+=a[i]*b[j];
    }
    for(U j=0;j<d;j++){
      if(j+d<c.size())c[j]+=z*reduce(std::move(c[j+d]),U0);
      c[j]=reduce(std::move(c[j]),U0);
    }
    c.resize(d);
    return c;
  }
};

static Z descent(V a,const Ring& ring,bool verbose=false){
  for(U d=a.size();d>1;d/=3){
    check(d%3==0,"tower degree");
    if(verbose)std::cout<<"  cubic stage "<<d<<" -> "<<d/3<<std::endl;
    V A(d/3),B(d/3),C(d/3);
    for(U i=0;i<d/3;i++){
      A[i]=std::move(a[3*i]);B[i]=std::move(a[3*i+1]);C[i]=std::move(a[3*i+2]);
    }
    auto cube=[&](const V &v){return ring.mul(ring.mul(v,v),v);};
    V x=cube(A);
    auto accum=[&](const V&v,int k){
      for(U i=0;i<x.size();i++)x[i]=reduce(x[i]+k*v[i],ring.U0);
    };
    accum(ring.shift(cube(B),1),1);
    accum(ring.shift(cube(C),2),1);
    accum(ring.shift(ring.mul(ring.mul(A,B),C),1),-3);
    a=std::move(x);
  }
  return std::move(a[0]);
}
static Z branch(const V&a,const Z&z,const Z&U0,bool verbose=false){
  const U h=a.size()/3;
  V v(h);
  for(U i=0;i<h;i++)v[i]=reduce((a[i]-a[i+2*h])+z*(a[i+h]-a[i+2*h]),U0);
  return descent(std::move(v),Ring{U0,z},verbose);
}
static Z cap(const V&a,const Z&z,const Z&U0,bool verbose=false){
  Z result=U0;
  for(int i=0;i<2;i++){
    Z z0=i?reduce(-1-z,U0):z;
    if(verbose)std::cout<<"branch "<<i+1<<" of 2"<<std::endl;
    const Z v=branch(a,z0,U0,verbose);
    const Z g=gcd(v,U0);
    if(verbose)std::cout<<"branch "<<i+1<<" gcd_bits="<<mpz_sizeinbase(g.get_mpz_t(),2)
      <<(g==1?" UNIT":" NONUNIT")<<std::endl;
    result=reduce(result==U0&&i==0?Z(v):Z(result*v),U0);
  }
  return gcd(result,U0);
}
static U root(U p,U d){
  for(U a=2;a<p;a++){
    U z=power(a,(p-1)/d,p);
    if(power(z,d/3,p)!=1)return z;
  }
  throw std::runtime_error("primitive root");
}
static void controls(){
  for(U d:{3UL,9UL,27UL,81UL,243UL}){
    U p=1+d;
    while(!prime(p))p+=d;
    U q=p+d;
    while(!prime(q))q+=d;
    const U x=root(p,d), y=root(q,d), w=power(x,d/3,p),v=power(y,d/3,q);
    const U z=w+p*((v+q-w%q)*power(p%q,q-2,q)%q);
    const Z U0=p*q;
    for(U iter=0;iter<8;iter++){
      V a(d);
      for(U j=0;j<d;j++)a[j]=Z(long((j*j*137+iter*419+j*iter*31)%2741)-1370);
      Z A=branch(a,Z(z),U0),B=branch(a,reduce(-1-Z(z),U0),U0),T=reduce(A*B,U0);
      for(U p0:{p,q}){
        const U r=p0==p?x:y;
        U N=1;
        for(U i=1;i<d;i++)if(i%3){
          U u=power(r,i,p0),v0=0;
          for(U k=d;k-->0;)v0=(v0*u+mpz_fdiv_ui(a[k].get_mpz_t(),p0))%p0;
          N=N*v0%p0;
        }
        check(N==mpz_fdiv_ui(T.get_mpz_t(),p0),"branch composition vs split control");
      }
    }
  }
  for(U d:{3UL,9UL,27UL}){
    Z U0=1,z=37;
    mpz_mul_2exp(U0.get_mpz_t(),U0.get_mpz_t(),2097);
    U0-=193;
    Ring r{U0,z};
    for(U it=0;it<6;it++){
      V a(d),b(d);
      for(U j=0;j<d;j++){
        a[j]=j+17;b[j]=j*17+it+91;
        mpz_pow_ui(a[j].get_mpz_t(),a[j].get_mpz_t(),197+it+j);
        mpz_pow_ui(b[j].get_mpz_t(),b[j].get_mpz_t(),181+j);
        if((j+it)%2)a[j]=-a[j];
        if(j%3)b[j]=-b[j];
        a[j]=reduce(a[j],U0);b[j]=reduce(b[j],U0);
      }
      check(r.mul(a,b,true)==r.mul(a,b,false),"packed arithmetic versus dense");
      check(r.mul(b,b,true)==r.mul(b,b,false),"packed squaring versus dense");
    }
  }
  std::cout<<"80 independent resultant controls and 36 signed packing checks PASS"<<std::endl;
}
int main(int argc,char**argv){
  if(argc==2&&std::string(argv[1])=="--control"){controls();return 0;}
  check(argc>=4,"usage: caps U FOLD81 --full | (--rows a j... )");
  auto U0=readone(argv[1]);
  U n,d;auto F=readraw(argv[2],n,d);
  check(n==26040609&&d==81&&U0>0&&power(mpz_fdiv_ui(U0.get_mpz_t(),7),3,7)==6,"pinned input invariants");
  const auto z=canonical(F,U0);
  std::cout<<"canonical cubic root verified"<<std::endl;
  if(std::string(argv[3])=="--full"){
    const Z g=cap(F,z,U0,true);
    std::cout<<"full conductor 81 gcd_bits="<<mpz_sizeinbase(g.get_mpz_t(),2)<<(g==1?" UNIT":" NONUNIT")<<std::endl;
    return 0;
  }
  check(std::string(argv[3])=="--rows"&&argc>=6,"relative row syntax");
  U a=std::stoul(argv[4]),g=1;
  for(U k=0;k<a;k++)g*=3;
  for(int h=5;h<argc;h++){
    U j=std::stoul(argv[h]),t=1;
    check(a>=1&&j>a&&j<=12,"relative indices");
    for(U k=a;k<j;k++)t*=3;
    U m=n/t;
    check(n%t==0&&m%g==0,"relative dimensions");
    std::cout<<"starting a="<<a<<" j="<<j<<" m="<<m<<" g="<<g<<std::endl;
    const Z D=denominator(m);
    auto P=fold(m,g,t,D);
    const Z G=cap(P,z,U0,true);
    std::cout<<"a="<<a<<" j="<<j<<" shortened gcd_bits="<<mpz_sizeinbase(G.get_mpz_t(),2)<<(G==1?" UNIT":" NONUNIT")<<std::endl;
  }
}
