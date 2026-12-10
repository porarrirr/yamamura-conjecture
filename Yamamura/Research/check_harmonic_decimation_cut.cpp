// Exact GMP replay, see research/strategies/harmonic-decimation-cut.md.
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

int main(int argc, char** argv) {
  constexpr U n=1750329;
  if (argc==5 && std::string(argv[1])=="--fold") {
    const U t=std::stoul(argv[2]),d=std::stoul(argv[3]);
    check(t>0 && d>0 && n%t==0 && n/t%d==0 && d<=729,"fold arguments");
    const U m=n/t;
    dump(argv[4],fold(m,d,t,denominator(m)));
    return 0;
  }
  check(argc<=2,"expected [upper raw output], or --fold t d output");
  const Z D=denominator(n);
  const Z r9=short_norm(n,9,1,D), upper=remove_low(r9,D);
  if (argc==2) dump(argv[1],{upper});
  const Z r3=short_norm(n,3,1,D);
  check(r9==upper*73*30529*233713,"actual low part of R9");
  check(power(mpz_fdiv_ui(upper.get_mpz_t(),7),3,7)==6,"negative upper symbol mod 7");
  check(gcd(upper,r3)==1,"exact exclusion against R3");
  std::cout<<"R9 upper bits "<<mpz_sizeinbase(upper.get_mpz_t(),2)
           <<"; gcd with R3 = 1"<<std::endl;
  for(U j=3;j<=6;++j) for(U a=1;a<=2;++a) {
    U t=1;
    for(U k=a;k<j;++k)t*=3;
    check(n%t==0,"decimation length");
    const U m=n/t,d=a==1?3:9;
    const Z r=short_norm(m,d,t,denominator(m)),g=gcd(upper,r);
    std::cout<<"j="<<j<<" a="<<a<<" t="<<t<<" m="<<m
             <<" gcd bits="<<mpz_sizeinbase(g.get_mpz_t(),2)<<std::endl;
    check(g==1,"exact exclusion at nonsplit stratum");
  }
}
