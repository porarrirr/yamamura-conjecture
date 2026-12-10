// Fold, denominator and base-case setup adapted from porarrirr/yamamura-conjecture PR #550.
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

static Z quad_norm(const Z& a,const Z& b) { return a*a-a*b+b*b; }

static U power(U a, U e, U p) {
  U r=1;
  for (;e;e>>=1,a=a*a%p) if(e&1) r=r*a%p;
  return r;
}

// General cubic descent for the explicitly bounded d=3^a rows.
// Addition and multiplication reduce by y^(2h)+y^h+1.
static V quotient(V v,U h) {
  v.resize(3*h);
  for(U j=0;j<h;j++) {v[j]-=v[j+2*h]; v[j+h]-=v[j+2*h];}
  v.resize(2*h);
  return v;
}
static V norm_mul(const V& a,const V& b,U h) {
  const U k=2*h;
  size_t mA=0,mB=0;
  for(U i=0;i<k;i++){
    mA=std::max(mA,mpz_sizeinbase(a[i].get_mpz_t(),2));
    mB=std::max(mB,mpz_sizeinbase(b[i].get_mpz_t(),2));
  }
  V v(3*h);
  if(k<=128 && mA+mB>1000000){
    constexpr U cap=10;
    U extra=3;for(U p=cap;p>0;p>>=1)extra++;
    const U W=mA+mB+extra;
    auto pack=[&](const V& x,U l,U width){
      Z A=0;
      for(U i=l+width;i-->l;){mpz_mul_2exp(A.get_mpz_t(),A.get_mpz_t(),W);A+=x[i];}
      return A;
    };
    Z digit,base;
    mpz_setbit(base.get_mpz_t(),W);
    const bool square=a.data()==b.data();
    for(U i=0;i<k;i+=cap){
      const U ai=std::min(cap,k-i);
      const Z A=pack(a,i,ai);
      for(U j=square?i:0;j<k;j+=cap){
        const U bj=std::min(cap,k-j);
        Z z=square&&i==j?A*A:A*pack(b,j,bj);
        const int scale=square&&i!=j?2:1;
        for(U l=0;l<ai+bj-1;l++){
          mpz_fdiv_r_2exp(digit.get_mpz_t(),z.get_mpz_t(),W);
          if(mpz_tstbit(digit.get_mpz_t(),W-1))digit-=base;
          z-=digit;
          mpz_tdiv_q_2exp(z.get_mpz_t(),z.get_mpz_t(),W);
          v[(i+j+l)%(3*h)]+=scale*digit;
        }
        check(z==0,"blocked signed polynomial lane remainder");
      }
    }
  }else{
    for(U i=0;i<k;i++)for(U j=0;j<k;j++) v[(i+j)%(3*h)]+=a[i]*b[j];
  }
  return quotient(std::move(v),h);
}
static V norm_shift(V a,U h,U k) {
  V v(3*h);
  for(U i=0;i<2*h;i++)v[(i+k)%(3*h)]=std::move(a[i]);
  return quotient(std::move(v),h);
}
static Z tower(V a,U h) {
  if(h==1)return quad_norm(a[0],a[1]);
  U q=h/3;
  V A(2*q),B(2*q),C(2*q);
  for(U i=0;i<2*q;i++){
    A[i]=std::move(a[3*i]);B[i]=std::move(a[3*i+1]);C[i]=std::move(a[3*i+2]);
  }
  auto cube_q=[&](const V& v){return norm_mul(norm_mul(v,v,q),v,q);};
  V x=cube_q(A);
  auto accum=[&](const V& y,int scale) {
    for(U i=0;i<2*q;i++)x[i]+=scale*y[i];
  };
  accum(norm_shift(cube_q(B),q,1),1);
  accum(norm_shift(cube_q(C),q,2),1);
  accum(norm_shift(norm_mul(norm_mul(A,B,q),C,q),q,1),-3);
  std::cout<<"finished exact cubic level "<<3*h<<std::endl;
  return tower(std::move(x),q);
}
static void control(U n,U d,U t,const Z& D,const Z& R) {
  U p=(n/d+1)*d+1;
  for(int reps=0;reps<2;++reps){
    for(;;p+=d){
      bool prime=true;
      for(U j=2;j<=p/j;++j)if(p%j==0){prime=false;break;}
      if(prime)break;
    }
    U r=1;
    for(U b=2;r==1||power(r,d/3,p)==1;++b) r=power(b,(p-1)/d,p);
    std::vector<U> inv(n+1), col(d);
    if(n) inv[1]=1;
    col[0]=t%p;
    for(U k=1;k<=n;k++){
      if(k>1)inv[k]=p-(p/k)*inv[p%k]%p;
      col[k%d]=(col[k%d]+inv[k])%p;
    }
    U v=1;
    for(U i=1;i<d;++i) if(i%3){
      U y=power(r,i,p),s=0;
      for(U k=d;k-->0;)s=(s*y+col[k])%p;
      v=v*s%p;
    }
    v=v*power(mpz_fdiv_ui(D.get_mpz_t(),p),d-d/3,p)%p;
    check(v==mpz_fdiv_ui(R.get_mpz_t(),p),"independent modular product");
    p+=d;
  }
}

static void check_blocked_products(){
  for(U h:{1UL,9UL,27UL}){
    for(U seed:{0UL,1UL,2UL}){
      V a(2*h),b(2*h);
      for(U i=0;i<2*h;i++){
        a[i]=i+3;b[i]=i*7+seed+5;
        mpz_pow_ui(a[i].get_mpz_t(),a[i].get_mpz_t(),50000+seed*101+i*91);
        mpz_pow_ui(b[i].get_mpz_t(),b[i].get_mpz_t(),70000+seed*117+i*111);
        mpz_mul_2exp(a[i].get_mpz_t(),a[i].get_mpz_t(),650000+i);
        mpz_mul_2exp(b[i].get_mpz_t(),b[i].get_mpz_t(),560000+i);
        if((i+seed)%2)a[i]=-a[i];
        if((i+2*seed)%3)b[i]=-b[i];
      }
      auto simple=[&](const V&x,const V&y){
        V v(3*h);
        for(U i=0;i<x.size();i++)for(U j=0;j<y.size();j++)v[(i+j)%(3*h)]+=x[i]*y[j];
        return quotient(std::move(v),h);
      };
      check(norm_mul(a,b,h)==simple(a,b),"signed blocked product vs dense exact");
      check(norm_mul(a,a,h)==simple(a,a),"signed blocked square vs dense exact");
    }
  }
  std::cout<<"18 blocked signed comparisons against exact dense arithmetic PASS"<<std::endl;
}
int main(int argc,char **argv) {
  if(argc==2&&std::string(argv[1])=="--control-packed"){check_blocked_products();return 0;}
  check(argc==5,"usage: relative-cap U a j n");
  auto f=std::fopen(argv[1],"rb");
  Z upper;
  check(f && mpz_inp_raw(upper.get_mpz_t(),f) && std::fgetc(f)==EOF,"load exact U");
  std::fclose(f);
  check(upper>0 && power(mpz_fdiv_ui(upper.get_mpz_t(),7),3,7)==6,"positive U and negative 7-symbol");
  const U n=std::stoul(std::string(argv[4]));
  auto row=[&](U a,U j){
    U t=1,d=1;
    for(U k=0;k<a;k++)d*=3;
    for(U k=a;k<j;k++)t*=3;
    U m=n/t;
    check(n%t==0 && m%d==0,"decimation indices");
    const Z D=denominator(m);
    auto P=fold(m,d,t,D);
    const Z N=tower(quotient(std::move(P),d/3),d/3);
    check(N>0,"positive norm");
    control(m,d,t,D,N);
    const Z g=gcd(upper,N);
    std::cout<<"j="<<j<<" a="<<a<<" t="<<t<<" m="<<m<<" lower="<<d
      <<" norm_bits="<<mpz_sizeinbase(N.get_mpz_t(),2)<<" gcd_bits="
      <<mpz_sizeinbase(g.get_mpz_t(),2);
    if(g!=1 && mpz_sizeinbase(g.get_mpz_t(),2)<1000)std::cout<<" gcd="<<g;
    std::cout<<std::endl;
  };
  std::cout<<"upper_bits="<<mpz_sizeinbase(upper.get_mpz_t(),2)<<std::endl;
  const U a=std::stoul(std::string(argv[2])),j=std::stoul(std::string(argv[3]));
  check(1<=a && a<j && j<=12,"valid relative levels");
  row(a,j);
}
