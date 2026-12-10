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

int main(int argc,char** argv){
  check(argc==3,"usage: fold243 RAW_FOLD81 OUTPUT");
  constexpr U n=26040609,d=243;
  std::cout<<"computing denominator"<<std::endl;
  Z D=denominator(n);
  std::cout<<"computing 243 folded coefficients"<<std::endl;
  V X=fold(n,d,1,D);
  std::cout<<"original-degree modular checks"<<std::endl;
  checkpoint_controls(n,X);
  auto f=std::fopen(argv[1],"rb");
  U m,k;
  check(f&&std::fscanf(f,"YAMARAM %lu %lu",&m,&k)==2&&std::fgetc(f)=='\n'
    &&m==n&&k==81,"stage1");
  V A(81),B(81);Z z;
  for(U j=0;j<k;j++){
    check(mpz_inp_raw(z.get_mpz_t(),f)>0,"input coordinate");
    A[j%81]+=z;
  }
  check(std::fgetc(f)==EOF,"checkpoint length");std::fclose(f);
  for(U j=0;j<d;j++)B[j%81]+=X[j];
  check(A==B,"exact 81-fold overlap");
  std::cout<<"81 exact overlap coefficients PASS"<<std::endl;
  std::string target=argv[2], tmp=target+".tmp";
  f=std::fopen(tmp.c_str(),"wb");
  check(f!=nullptr,"write checkpoint");
  check(std::fprintf(f,"YAMARAM %lu %lu\n",n,d)>0,"checkpoint header");
  for(const auto& v:X)check(mpz_out_raw(f,v.get_mpz_t())>0,"write coordinate");
  check(!std::fclose(f)&&!std::rename(tmp.c_str(),target.c_str()),"save");
  std::cout<<"verified 243-fold checkpoint saved"<<std::endl;
}
