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

// Arithmetic in Z[y]/Phi_3(y), y^2=-y-1.
struct E { Z a,b; };
static E operator+(const E& u,const E& v) { return {u.a+v.a,u.b+v.b}; }
static E operator*(const E& u,const E& v) {
  const Z w=u.b*v.b;
  return {u.a*v.a-w,u.a*v.b+u.b*v.a-w};
}
static E mul_y(const E& u) { return {-u.b,u.a-u.b}; }
static E cube(const E& u) { return u*u*u; }
static Z quad_norm(const E& u) { return u.a*u.a-u.a*u.b+u.b*u.b; }

static Z exact_norm(const V& a) {
  if (a.size()==3) return quad_norm({a[0]-a[2],a[1]-a[2]});
  check(a.size()==9,"supported base conductor");
  const auto coord = [&](U i){return E{a[i]-a[i+6],a[i+3]-a[i+6]};};
  const E u=coord(0),v=coord(1),w=coord(2),z=mul_y(u*v*w);
  return quad_norm(cube(u)+mul_y(cube(v))+mul_y(mul_y(cube(w)))+E{-3*z.a,-3*z.b});
}

static U power(U a, U e, U p) {
  U r=1;
  for (;e;e>>=1,a=a*a%p) if(e&1) r=r*a%p;
  return r;
}

// Independent replay: use modular harmonic inverses, then multiply evaluations
// at all primitive roots. These primes split both 3 and 9.
static void check_root_product(U n,U d,U constant,const Z& D,const Z& R) {
  for (U p:{2000107UL,2000143UL,2000269UL}) {
    check(p>n && (p-1)%9==0,"control prime range");
    for(U i=2;i<=p/i;++i) check(p%i!=0,"control primality");
    U root=1;
    for (U i=2; root==1 || power(root,d/3,p)==1; ++i) {
      check(i<p,"primitive root search");
      root=power(i,(p-1)/d,p);
    }
    std::vector<U> inv(n+1),col(d);
    if(n) inv[1]=1;
    col[0]=constant%p;
    for(U k=1;k<=n;++k) {
      if(k>1) inv[k]=p-(p/k)*inv[p%k]%p;
      col[k%d]=(col[k%d]+inv[k])%p;
    }
    U result=1;
    for(U i=1;i<d;++i) if(i%3) {
      const U u=power(root,i,p);
      U v=0;
      for(U j=d;j-->0;) v=(v*u+col[j])%p;
      result=result*v%p;
    }
    result=result*power(mpz_fdiv_ui(D.get_mpz_t(),p),d-d/3,p)%p;
    check(result==mpz_fdiv_ui(R.get_mpz_t(),p),"independent root product");
  }
}

static Z short_norm(U n,U d,U constant,const Z& D) {
  Z R=exact_norm(fold(n,d,constant,D));
  check(R>0,"nonzero norm");
  check_root_product(n,d,constant,D,R);
  return R;
}

static Z remove_low(Z r,const Z& D) {
  for(Z g=gcd(r,D);g!=1;g=gcd(r,D))
    mpz_divexact(r.get_mpz_t(),r.get_mpz_t(),g.get_mpz_t());
  return r;
}

static void dump(const std::string& name, const V& a) {
  FILE* f=std::fopen(name.c_str(),"wb");
  check(f!=nullptr,"open certificate data");
  for(auto& c:a) check(mpz_out_raw(f,c.get_mpz_t())>0,"write certificate data");
  check(std::fclose(f)==0,"close certificate data");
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
    U extra=3;for(U p=k;p>0;p>>=1)extra++;
    const U W=mA+mB+extra;
    auto pack=[&](const V& x){
      Z A=0;
      for(U i=k;i-->0;){mpz_mul_2exp(A.get_mpz_t(),A.get_mpz_t(),W); A+=x[i];}
      return A;
    };
    Z z=pack(a)*pack(b), c, B;
    mpz_setbit(B.get_mpz_t(),W);
    for(U i=0;i<2*k-1;i++){
      mpz_fdiv_r_2exp(c.get_mpz_t(),z.get_mpz_t(),W);
      if(mpz_tstbit(c.get_mpz_t(),W-1))c-=B;
      z-=c;
      mpz_tdiv_q_2exp(z.get_mpz_t(),z.get_mpz_t(),W);
      v[i%(3*h)]+=c;
    }
    check(z==0,"packed polynomial multiplication remainder");
  }else{
    for(U i=0;i<k;i++)for(U j=0;j<k;j++) v[(i+j)%(3*h)]+=a[i]*b[j];
  }
  return quotient(std::move(v),h);
}
static V norm_shift(const V& a,U h,U k) {
  V v(3*h);
  for(U i=0;i<2*h;i++)v[(i+k)%(3*h)]=a[i];
  return quotient(std::move(v),h);
}
static Z tower(V a,U h) {
  if(h==1)return quad_norm({a[0],a[1]});
  U q=h/3;
  V A(2*q),B(2*q),C(2*q);
  for(U i=0;i<2*q;i++){
    A[i]=std::move(a[3*i]);B[i]=std::move(a[3*i+1]);C[i]=std::move(a[3*i+2]);
  }
  auto cube_q=[&](const V& v){return norm_mul(norm_mul(v,v,q),v,q);};
  V x=cube_q(A), y=norm_shift(cube_q(B),q,1), z=norm_shift(cube_q(C),q,2);
  V w=norm_shift(norm_mul(norm_mul(A,B,q),C,q),q,1);
  for(U i=0;i<2*q;i++)x[i]+=y[i]+z[i]-3*w[i];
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

static U denom_mod(U n,U p){
  std::vector<bool> sieve(n+1,true);
  U D=1;
  for(U q=2;q<=n;q++)if(sieve[q]){
    if(q<=n/q)for(U j=q*q;j<=n;j+=q)sieve[j]=false;
    U a=q;while(a<=n/q)a*=q;D=D*a%p;
  }
  return D;
}
static void checkpoint_controls(U n,const V& a){
  U d=a.size(),p=(n/d+1)*d+1;
  for(int rep=0;rep<3;rep++,p+=d){
    for(;;p+=d){
      bool prime=true;
      for(U j=2;j<=p/j;j++)if(p%j==0){prime=false;break;}
      if(prime)break;
    }
    U D=denom_mod(n,p);
    std::vector<U> inv(n+1), col(d);
    inv[1]=1;col[0]=1;
    for(U k=1;k<=n;k++){
      if(k>1)inv[k]=p-(p/k)*inv[p%k]%p;
      col[k%d]=(col[k%d]+inv[k])%p;
    }
    for(U j=0;j<d;j++)check(col[j]*D%p==mpz_fdiv_ui(a[j].get_mpz_t(),p),"independent original-degree congruence");
    std::cout<<"original-degree modular coefficient check p="<<p<<" rows="<<d<<" PASS"<<std::endl;
  }
}
static void full_checkpoint(const char * file,const Z& U0,bool low_only,bool project){
  auto f=std::fopen(file,"rb");
  U n, k; int stage;
  check(f&&std::fscanf(f,"YAMA1 %lu %d %lu",&n,&stage,&k)==3 && std::fgetc(f)=='\n' &&
    n==26040609 && stage==1 && k==189,"unexpected harmonic checkpoint header");
  V F(27);
  Z z;
  for(U j=0;j<k;j++){
    check(mpz_inp_raw(z.get_mpz_t(),f)>0,"checkpoint mpz");
    F[j%27]+=z;
  }
  check(std::fgetc(f)==EOF,"unexpected bytes");std::fclose(f);
  checkpoint_controls(n,F);
  if(project){
    for(U t:{3UL,9UL}){
      const U d=27/t;
      V row(d);
      for(U j=0;j<d;j++)row[j]=F[t*j];
      const Z N=tower(quotient(std::move(row),d/3),d/3);
      const Z g=gcd(N,U0);
      std::cout<<"checkpoint relative j=3 lower="<<d<<" t="<<t
        <<" norm_bits="<<mpz_sizeinbase(N.get_mpz_t(),2)
        <<" gcd_bits="<<mpz_sizeinbase(g.get_mpz_t(),2)
        <<(g==1?" UNIT":" NOT UNIT")<<std::endl;
    }
    return;
  }
  for(U d:{3UL,9UL,27UL}){
    if(low_only && d==27)break;
    V C(d);
    for(U i=0;i<27;i++)C[i%d]+=F[i];
    const Z R=tower(quotient(std::move(C),d/3),d/3);
    check(R>0,"positive actual norm");
    const Z g=gcd(R,U0);
    std::cout<<"full conductor="<<d<<" raw norm bits="<<mpz_sizeinbase(R.get_mpz_t(),2)<<" gcd bits="<<mpz_sizeinbase(g.get_mpz_t(),2)<<
      (g==1?" UNIT":(g==U0?" FULL COFACTOR":" PARTIAL"))<<std::endl;
  }
}
static void split_root_check(const char* path,const Z& upper){
  auto f=std::fopen(path,"rb");
  U n,k;int st;
  check(f&&std::fscanf(f,"YAMA1 %lu %d %lu",&n,&st,&k)==3&&std::fgetc(f)=='\n'
    && n==26040609 && st==1 && k==189,"root input");
  V A(3);Z z;
  for(U i=0;i<k;i++){
    check(mpz_inp_raw(z.get_mpz_t(),f)>0,"read coordinate");
    A[i%3]+=z;
  }
  check(std::fgetc(f)==EOF,"checkpoint trailing data");std::fclose(f);
  Z a=A[0]-A[2], b=A[1]-A[2];
  const Z g=gcd(upper,b);
  std::cout<<"R3 upper gcd with linear coefficient bits="<<mpz_sizeinbase(g.get_mpz_t(),2)<<std::endl;
  if(g!=1)return;
  check(mpz_invert(z.get_mpz_t(),b.get_mpz_t(),upper.get_mpz_t()),"invert coefficient");
  z=(-a*z)%upper;if(z<0)z+=upper;
  check((z*z+z+1)%upper==0,"cube root relation over the whole upper cofactor");
  check(gcd(upper,2*z+1)==1,"two cubic branches separated");
  std::cout<<"simple primitive cube root modulo entire U PASS"<<std::endl;
}
int main(int argc,char **argv) {
  check(argc==2 || argc==4 || argc==5,"usage: cap RAW [a j n]");
  auto f=std::fopen(argv[1],"rb");
  Z upper;
  check(f && mpz_inp_raw(upper.get_mpz_t(),f),"load U");
  std::fclose(f);
  check(upper>0 && power(mpz_fdiv_ui(upper.get_mpz_t(),7),3,7)==6,"positive U and negative 7-symbol");
  if(argc==4 && std::string(argv[2])=="--root-check"){split_root_check(argv[3],upper);return 0;}
  if(argc==4){
    const std::string flag(argv[2]);
    check(flag=="--checkpoint" || flag=="--low-only" || flag=="--project-27","checkpoint mode");
    full_checkpoint(argv[3],upper,flag=="--low-only",flag=="--project-27");
    return 0;
  }
  const U n=argc==5?std::stoul(std::string(argv[4])):26040609;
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
  if(argc==5) row(std::stoul(std::string(argv[2])),std::stoul(std::string(argv[3])));
  else {
    for(U gap=11;gap>0;--gap)for(U a=1;a+gap<=12 && a<=5;a++){
      U t=1,d=1;
      for(U k=0;k<gap;k++)t*=3;
      for(U k=0;k<a;k++)d*=3;
      if((n/t)*(d-d/3)<=2500000UL)row(a,a+gap);
    }
  }
}
