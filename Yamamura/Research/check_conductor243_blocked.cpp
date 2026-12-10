// Cubic descent adapted from PR #555. Bounded memory: buffered, limb-aligned packing.
#include <gmpxx.h>
#include <algorithm>
#include <cstring>
#include <limits>
#include <sys/resource.h>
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

static Z reduce(Z x,const Z& U0){
  mpz_fdiv_r(x.get_mpz_t(),x.get_mpz_t(),U0.get_mpz_t());
  return x;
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
static FILE* openfold(const char* path,U &n,U &d){
  FILE*f=std::fopen(path,"rb");
  check(f && std::fscanf(f,"YAMARAM %lu %lu",&n,&d)==2 && std::fgetc(f)=='\n',"read fold header");
  check(n==26040609 && d==243,"pinned fold indices");
  return f;
}
static void closefold(FILE*f){
  check(std::fgetc(f)==EOF && !std::fclose(f),"complete fold input");
}
static Z canonical(const char* path,const Z& U0){
  U n,d; FILE*f=openfold(path,n,d);
  V c(3); Z x;
  for(U j=0;j<d;j++){
    check(mpz_inp_raw(x.get_mpz_t(),f)>0,"read canonical coefficient");
    c[j%3]+=x;
  }
  closefold(f);
  Z A=c[0]-c[2], B=c[1]-c[2], z;
  check(mpz_invert(z.get_mpz_t(),B.get_mpz_t(),U0.get_mpz_t()),"R3 slope invertible");
  z=reduce(-A*z,U0);
  check(reduce(z*z+z+1,U0)==0 && gcd(2*z+1,U0)==1,"simple cube root");
  return z;
}
static V stream_branch(const char* path,const Z&z,const Z&U0) {
  U n,d; FILE*f=openfold(path,n,d);
  const U h=d/3;
  V a(h),b(h); Z x;
  for(auto &v:a)check(mpz_inp_raw(v.get_mpz_t(),f)>0,"read low block");
  for(auto &v:b)check(mpz_inp_raw(v.get_mpz_t(),f)>0,"read middle block");
  for(U j=0;j<h;j++){
    check(mpz_inp_raw(x.get_mpz_t(),f)>0,"read high coefficient");
    // z^2=-1-z. Release each middle coefficient as it is consumed.
    a[j]=reduce((a[j]-x)+z*(b[j]-x),U0);
    Z blank;mpz_swap(blank.get_mpz_t(),b[j].get_mpz_t());
  }
  closefold(f);
  return a;
}
static U lane_cap=14;
static Z packed_lanes(const V&v,U start,U count,U pitch){
  Z r;
  const U length=count*pitch;
  mp_limb_t* w=mpz_limbs_write(r.get_mpz_t(),length);
  std::fill_n(w,length,mp_limb_t(0));
  for(U i=0;i<count;i++){
    const Z& x=v[start+i];
    const U used=mpz_size(x.get_mpz_t());
    check(x>=0 && used<=pitch,"positive lane width");
    if(used)std::memcpy(w+i*pitch,mpz_limbs_read(x.get_mpz_t()),used*sizeof(mp_limb_t));
  }
  mpz_limbs_finish(r.get_mpz_t(),length);
  return r;
}
static void add_lanes(V&c,const Z &r,U offset,U count,U pitch){
  const U nr=mpz_size(r.get_mpz_t());
  const mp_limb_t *raw=mpz_limbs_read(r.get_mpz_t());
  Z coef;
  check(nr<=count*pitch,"product lane overflow");
  for(U j=0;j<count && j*pitch<nr;j++){
    const U used=std::min(pitch,nr-j*pitch);
    mp_limb_t* w=mpz_limbs_write(coef.get_mpz_t(),used);
    std::memcpy(w,raw+j*pitch,used*sizeof(mp_limb_t));
    mpz_limbs_finish(coef.get_mpz_t(),used);
    c[offset+j]+=coef;
  }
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
    V out(d);
    if(!packed){
      V c(2*d-1);
      for(U i=0;i<d;i++)for(U j=0;j<d;j++)c[i+j]+=a[i]*b[j];
      for(U j=0;j<d;j++){
        if(j+d<c.size())c[j]+=z*reduce(std::move(c[j+d]),U0);
        out[j]=reduce(std::move(c[j]),U0);
      }
      return out;
    }
    U ma=0,mb=0,extra=2;
    for(U i=0;i<d;i++){
      check(a[i]>=0&&b[i]>=0,"nonnegative modular representatives");
      ma=std::max<U>(ma,mpz_sizeinbase(a[i].get_mpz_t(),2));
      mb=std::max<U>(mb,mpz_sizeinbase(b[i].get_mpz_t(),2));
    }
    // Each lane sums at most w products and cannot carry into its neighbor.
    const U w=std::min(lane_cap,d);
    for(U e=w;e;e>>=1)extra++;
    const U pitch=(ma+mb+extra+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;
    const bool square=a.data()==b.data();
    const U nb=(d+w-1)/w;
    V band(2*w);
    for(U s=0;s<2*nb;s++){
      // All subproducts with i+j=s overlap only this band and the next one.
      for(U i=0;i<nb&&i<=s;i++){
        const U j=s-i;
        if(j>=nb||(square&&j<i))continue;
        const U ai=std::min(w,d-i*w),bj=std::min(w,d-j*w);
        const Z A=packed_lanes(a,i*w,ai,pitch);
        const Z r=square&&i==j?A*A:A*packed_lanes(b,j*w,bj,pitch);
        add_lanes(band,r,0,ai+bj-1,pitch);
        if(square&&i!=j)add_lanes(band,r,0,ai+bj-1,pitch);
      }
      // Next diagonals start at (s+1)*w, so these w coefficients are final.
      for(U l=0;l<w;l++){
        const U k=s*w+l;
        Z finished=std::move(band[l]);
        if(k<d)out[k]=reduce(std::move(finished),U0);
        else if(k<2*d-1)out[k-d]=reduce(out[k-d]+z*reduce(std::move(finished),U0),U0);
        else check(finished==0,"zero beyond convolution support");
        band[l]=std::move(band[l+w]);
      }
    }
    return out;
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
    if(verbose){
      struct rusage info{};
      if(getrusage(RUSAGE_SELF,&info)==0)
        std::cout<<"  stage peak resident KiB="<<info.ru_maxrss<<std::endl;
    }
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
  std::cout<<"80 independent resultant controls and 36 blocked/dense packing checks PASS"<<std::endl;
}
static void actual_fold_controls(const char* path){
  for(U p:{26047171UL,26049601UL,26053003UL}){
    check(prime(p)&&(p-1)%243==0,"actual control prime");
    const U r=root(p,243);
    U n,d;FILE*f=openfold(path,n,d);
    std::vector<U> a(d);Z c;
    for(U j=0;j<d;j++){
      check(mpz_inp_raw(c.get_mpz_t(),f)>0,"actual control coefficient");
      a[j]=mpz_fdiv_ui(c.get_mpz_t(),p);
    }
    closefold(f);
    for(U i:{1UL,2UL}){
      const Z mod=p,z=power(r,81*i,p);
      const Z got=descent(stream_branch(path,z,mod),Ring{mod,z});
      U want=1;
      for(U j=i;j<d;j+=3){
        const U y=power(r,j,p);
        U value=0;
        for(U k=d;k-->0;)value=(value*y+a[k])%p;
        want=want*value%p;
      }
      check(got==want,"streamed norm vs direct branch root product");
    }
    std::cout<<"actual streamed fold p="<<p<<" two branch root products PASS"<<std::endl;
  }
}
int main(int argc,char**argv){
  if(argc==3&&std::string(argv[1])=="--check-fold"){actual_fold_controls(argv[2]);return 0;}
  if(argc==2&&std::string(argv[1])=="--control"){
    for(U cap:{1UL,7UL,14UL,27UL}){lane_cap=cap;controls();}
    return 0;
  }
  check(argc==4||argc==5,"usage: conductor243 U FOLD243 BRANCH(1|2) [lanes]");
  if(argc==5)lane_cap=std::stoul(argv[4]);
  check(lane_cap>=1&&lane_cap<=27,"lane cap");
  const U which=std::stoul(argv[3]);
  check(which==1||which==2,"branch index");
  const auto U0=readone(argv[1]);
  check(U0>1&&power(mpz_fdiv_ui(U0.get_mpz_t(),7),3,7)==6,"pinned upper invariant");
  auto z=canonical(argv[2],U0);
  if(which==2)z=reduce(-1-z,U0);
  std::cout<<"canonical cubic root; branch "<<which<<"; lane cap "<<lane_cap<<std::endl;
  const Z value=descent(stream_branch(argv[2],z,U0),Ring{U0,z},true);
  const Z g=gcd(value,U0);
  std::cout<<"full conductor 243 branch "<<which<<" gcd_bits="<<mpz_sizeinbase(g.get_mpz_t(),2)
    <<(g==1?" UNIT":" NONUNIT")<<std::endl;
  struct rusage info{};
  if(getrusage(RUSAGE_SELF,&info)==0)
    std::cout<<"peak resident memory on Linux (KiB): "<<info.ru_maxrss<<std::endl;
}
