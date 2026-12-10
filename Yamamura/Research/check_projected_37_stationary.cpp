// Odd-residue-degree projection of #522's bounded-memory C++ census.
// Compile with g++ -O3 -std=c++20. Even residue degrees cannot affect valuation parity.
#include <algorithm>
#include <array>
#include <set>
#include <utility>
#include <type_traits>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using U = uint64_t;
using W = __uint128_t;
constexpr U batch = 8192;

static void require(bool ok, const char* msg) {
  if (!ok) throw std::runtime_error(msg);
}
struct PrimeField {
  using E = U;
  U p;
  U one() const { return 1; }
  U from(U v) const { return v%p; }
  U add(U a,U b) const { return a >= p-b ? a-(p-b) : a+b; }
  U mul(U a,U b) const { return U(W(a)*b%p); }
  U pow(U a,W e) const {
    U r=1;
    for (;e;e>>=1,a=mul(a,a)) if(e&1) r=mul(r,a);
    return r;
  }
  U inv(U a) const { require(a!=0,"zero inverse"); return pow(a,p-2); }
};
struct PrimeSquare {
  struct E { U low, high; bool operator==(const E&) const = default; };
  PrimeField F;
  E one() const { return {1,0}; }
  E from(U a) const { return {a%F.p,a/F.p%F.p}; }
  E add(E a,E b) const {
    U carry=a.low>=F.p-b.low;
    return {F.add(a.low,b.low), F.add(F.add(a.high,b.high),carry)};
  }
  E mul(E a,E b) const {
    W lo=W(a.low)*b.low;
    U hi=F.add(F.mul(a.low,b.high),F.mul(a.high,b.low));
    return {U(lo%F.p),F.add(U(lo/F.p),hi)};
  }
  E inv(E a) const {
    U x=F.inv(a.low);
    U correction=F.mul(x,mul(a,{x,0}).high);
    return {x,correction ? F.p-correction : 0};
  }
};

template<class Base>
struct Cube {
  using B = typename Base::E;
  using E = std::array<B,3>;
  Base F;
  U cubic;
  E from(U a) const { return {F.from(a),F.from(0),F.from(0)}; }
  E add(const E& a,const E& b) const {
    return {F.add(a[0],b[0]),F.add(a[1],b[1]),F.add(a[2],b[2])};
  }
  E mul(const E& a,const E& b) const {
    B C=F.from(cubic);
    return {
      F.add(F.mul(a[0],b[0]),F.mul(C,F.add(F.mul(a[1],b[2]),F.mul(a[2],b[1])))),
      F.add(F.add(F.mul(a[0],b[1]),F.mul(a[1],b[0])),F.mul(C,F.mul(a[2],b[2]))),
      F.add(F.add(F.mul(a[0],b[2]),F.mul(a[1],b[1])),F.mul(a[2],b[0]))
    };
  }
  E pow(E a,W e) const {
    E one=from(1);
    for(;e;e>>=1,a=mul(a,a)) if(e&1) one=mul(one,a);
    return one;
  }
};

// Emit inverses of first+step*j from the highest j down. The only
// expensive inverse per block is of the product of its denominators.
template<class Ring,class Callback>
static void inverses(const Ring& R,U first,U step,U count,Callback emit) {
  using E = typename Ring::E;
  std::vector<E> prefix(batch+1);
  for (U hi=count;hi;) {
    U lo=hi>batch ? hi-batch : 0;
    prefix[0]=R.one();
    for (U j=lo;j<hi;++j)
      prefix[j-lo+1]=R.mul(prefix[j-lo],R.from(first+step*j));
    E backward=R.inv(prefix[hi-lo]);
    for (U j=hi;j>lo;) {
      --j;
      emit(j,R.mul(prefix[j-lo],backward));
      backward=R.mul(backward,R.from(first+step*j));
    }
    hi=lo;
  }
}
static bool prime(U p) {
  if (p<2) return false;
  if (!(p&1)) return p==2;
  for (U d=3;d<=p/d;d+=2) if (!(p%d)) return false;
  return true;
}
static bool smooth37(U n) {
  if (!n) return false;
  for (U q:{3,7}) while(n%q==0) n/=q;
  return n==1;
}
static std::vector<U> divisors(U n) {
  std::vector<U> out{1};
  for (U q:{3,7}) {
    size_t count=out.size();
    for(U power=q;n%q==0;n/=q,power*=q)
      for(size_t i=0;i<count;++i) out.push_back(power*out[i]);
  }
  std::sort(out.begin(),out.end()); return out;
}
static U find_root(const PrimeField& F, U L) {
  if (L==1) return 1;
  for (U a=2;a<F.p;++a) {
    U w=F.pow(a,(F.p-1)/L);
    if ((L%3 || F.pow(w,L/3)!=1) && (L%7 || F.pow(w,L/7)!=1)) return w;
  }
  throw std::runtime_error("no primitive L-root");
}

static U noncube(const PrimeField& F) {
  for(U a=2;a<F.p;++a) if(F.pow(a,(F.p-1)/3)!=1) return a;
  throw std::runtime_error("noncube not found");
}
static Cube<PrimeField>::E cube_root_of_order(const Cube<PrimeField>& K,U L) {
  if(L==1) return K.from(1);
  W exponent=(W(K.F.p)*K.F.p*K.F.p-1)/L;
  using E=Cube<PrimeField>::E;
  auto test=[&](E a,E& w) {
    w=K.pow(a,exponent);
    return w!=K.from(0) &&
           (L%3 || K.pow(w,L/3)!=K.from(1)) &&
           (L%7 || K.pow(w,L/7)!=K.from(1));
  };
  E w;
  for(U i=0;i<32;++i)
    if(test({i%K.F.p,(i*i+1)%K.F.p,1},w)) return w;
  // Guaranteed fallback, not probabilistic certification.
  for(U c=0;c<K.F.p;++c) for(U b=0;b<K.F.p;++b) for(U a=0;a<K.F.p;++a)
    if(test({a,b,c},w)) return w;
  throw std::runtime_error("base cubic root not found");
}

// In-place-output, recursive mixed-radix DFT. Each recursive child
// reads a strided view of the original vector. At most O(L) words
// are live across the geometric recursion, including scratch output.
template<class K>
static void dft_impl(const K& F,const typename K::E* in,U stride,U len,
                     typename K::E w,typename K::E* out,typename K::E* scratch) {
  if (len==1) { *out=*in; return; }
  U r=len%3==0 ? 3 : 7, m=len/r;
  auto wm=F.pow(w,r);
  for (U s=0;s<r;++s) dft_impl(F,in+s*stride,stride*r,m,wm,
                                   out+s*m,scratch+len);
  auto z=F.pow(w,m), rz=F.from(1);
  for (U j=0;j<r;++j) {
    auto q=rz;
    for (U k=0;k<m;++k,q=F.mul(q,w)) {
      auto a=F.from(0);
      for (U s=r;s;--s) a=F.add(out[(s-1)*m+k],F.mul(q,a));
      scratch[k+j*m]=a;
    }
    rz=F.mul(rz,z);
  }
  std::copy(scratch,scratch+len,out);
}
template<class K>
static typename K::E at(const K& F,const std::vector<typename K::E>& b,typename K::E y) {
  auto a=F.from(0);
  for(auto i=b.rbegin();i!=b.rend();++i) a=F.add(*i,F.mul(a,y));
  return a;
}
struct Stationary { U f,index; bool operator==(const Stationary&) const = default; };

template<class K>
static std::vector<Stationary> census(U n,PrimeField F,const K& K0,U L,
                                      typename K::E w,U* rows_out=nullptr, U* total_out=nullptr,
                                      size_t record_limit=std::numeric_limits<size_t>::max(), U roots=0) {
  if(!roots)roots=n;
  require(n%roots==0&&roots%L==0,"projected root subgroup divides original degree");
  std::vector<Stationary> S;
  using E=typename K::E;
  std::vector<U> b(L);
  std::vector<E> lifted(L), out(L), scratch(2*L);
  U rows=0, geometric_mass=0, stationary_mass=0;
  for(U f:divisors(roots/L)) {
    std::vector<U> indices;
    for(U i=1;i<L;++i) {
      if ((f%3==0 && i%3==0) || (f%7==0 && i%7==0)) continue;
      indices.push_back(i);
    }
    geometric_mass+=f*indices.size();
    for (U r=0;r<f && !indices.empty();++r) {
      ++rows;
      std::fill(b.begin(),b.end(),0);
      if (!r) {
        // f times the r=0 coefficient, not just the harmonic tail.
        b[0]=f;
        inverses(F,1,1,n/f,[&](U j,U inv) {
          U k=(j+1)%L;
          b[k]=F.add(b[k],inv);
        });
      } else {
        inverses(F,r,f,(n-r)/f+1,[&](U j,U inv) {
          U k=j%L;
          b[k]=F.add(b[k],inv);
        });
      }
      for(U i=0;i<L;++i) lifted[i]=K0.from(b[i]);
      if (indices.size()>32) {
        dft_impl(K0,lifted.data(),1,L,w,out.data(),scratch.data());
        std::erase_if(indices,[&](U i) {return out[i]!=K0.from(0);});
      } else {
        std::erase_if(indices,[&](U i) {return at(K0,lifted,K0.pow(w,i))!=K0.from(0);});
      }
    }
    stationary_mass+=f*indices.size();
    for(U i:indices) if(S.size()<record_limit) S.push_back({f,i});
  }
  require(geometric_mass==roots-1,"binomial inventory does not cover G_roots");
  if(rows_out) *rows_out=rows;
  if(total_out) *total_out=stationary_mass;
  return S;
}

static PrimeSquare::E station_value(U n,U p,U z) {
  PrimeSquare R{{p}};
  auto sum=R.from(0), x=R.from(z);
  inverses(R,1,1,n,[&](U,PrimeSquare::E inv) {
    sum=R.mul(x,R.add(inv,sum));
  });
  return R.add(sum,R.one());
}

static bool lowzero(PrimeSquare::E v) { return v.low==0; }
static bool lowzero(const Cube<PrimeSquare>::E& v) {
  return std::all_of(v.begin(),v.end(),[](auto x){return lowzero(x);});
}
// Descending coefficients, including zero coefficients and constant, give
// Horner on each column in the basis 1,X,...,X^(f-1) modulo X^f-y.
template<class Lift,class Feed>
static std::vector<typename Lift::E> column_horner(const Lift& K2,U f,
                                                   typename Lift::E y,Feed feed) {
  std::vector<typename Lift::E> col(f,K2.from(0));
  feed([&](U k,typename Lift::E a) {
    U r=k%f;
    col[r]=K2.add(K2.mul(y,col[r]),a);
  });
  return col;
}
template<class Lift>
static bool depth_one(U n, const PrimeSquare& R,const Lift& K2,U f,
                      typename Lift::E y) {
  auto col=column_horner(K2,f,y,[&](auto emit) {
    inverses(R,1,1,n,[&](U j,PrimeSquare::E v) {
      typename Lift::E lift;
      if constexpr (std::is_same_v<Lift,PrimeSquare>) lift=v;
      else lift={v,R.from(0),R.from(0)};
      emit(j+1,lift);
    });
    emit(0,K2.from(1));
  });
  bool nonzero=false;
  for(const auto& a:col) {
    require(lowzero(a),"inconsistent stationary binomial");
    if(a!=K2.from(0)) nonzero=true;
  }
  return nonzero;
}
static U measure(U n,U p,U cap=2000000) {
  require(n>1 && smooth37(n),"degree must be >1 and supported on {3,7}");
  require(p>n && p<=1000000000000ULL && prime(p),"need prime n<p<=10^12");
  U N=n;
  if(p%3!=1)while(N%3==0)N/=3;
  if(!(p%7==1||p%7==2||p%7==4))while(N%7==0)N/=7;
  if(N==1){std::cout<<"n="<<n<<" p="<<p<<" oddSectorN=1 stationary=0\n";return 0;}
  U k=(N%7==0&&p%7!=1)?3:1;
  require(k==1||p%3==1,"this implementation needs p=1 mod3 when the retained 7-sector requires a cubic base");
  W size=k==1 ? W(p) : W(p)*p*p;
  U L=std::gcd(N,U((size-1)%N));
  require(L<=cap,"base-root memory limit: raise the supplied max-base explicitly");
  PrimeField F{p};
  U rows=0,total=0,c=k==1 ? 0 : noncube(F);
  Cube<PrimeField> K{F,c};
  U w=k==1 ? find_root(F,L) : 0;
  auto w3=k==3 ? cube_root_of_order(K,L) : K.from(0);
  std::vector<Stationary> S=k==1 ? census(n,F,F,L,w,&rows,&total,4096,N) :
                                        census(n,F,K,L,w3,&rows,&total,4096,N);
  std::cout << "n=" << n << " p=" << p << " oddSectorN=" << N << " baseDegree=" << k
            << " L=" << L << " rows=" << rows << " stationary=" << total;
  if(total==1) {
    U index=S[0].index;
    U z;
    if (k==1) z=F.pow(w,index);
    else {
      auto y=K.pow(w3,index);
      require(y[1]==0 && y[2]==0,"singleton not in prime field");
      z=y[0];
    }
    U order=L/std::gcd(L,index);
    auto v=station_value(n,p,z);
    require(v.low==0,"inconsistent stationary root");
    std::cout << " root=" << z << " order=" << order << " depth1Digit=" << v.high;
    if(v.high) { std::cout<<" oddParity=1"; if(N==n)std::cout<<" exactValuation=1"; }
  } else if(total>1 && total<=4096) {
    bool all_depth_one=true;
    std::set<std::pair<U,U>> done;
    PrimeSquare R{{p}};
    Cube<PrimeSquare> K2{R,c};
    U actual_orbits=0;
    for(auto [f,i]:S) {
      if(done.contains({f,i})) continue;
      ++actual_orbits;
      U j=i;
      do {
        done.emplace(f,j);
        j=U(W(j)*p%L);
      } while (j!=i);
      bool ok;
      if(k==1) ok=depth_one(n,R,R,f,R.from(F.pow(w,i)));
      else {
        auto y=K.pow(w3,i);
        ok=depth_one(n,R,K2,f,{R.from(y[0]),R.from(y[1]),R.from(y[2])});
      }
      all_depth_one=all_depth_one&&ok;
    }
    require(done.size()==S.size(),"nonclosed Frobenius orbits");
    std::cout << " rationalOrbits=" << actual_orbits
              << " allDepthOne=" << all_depth_one;
    if(all_depth_one && total%2){std::cout<<" oddParity=1";if(N==n)std::cout<<" exactValuation="<<total;}
  }
  std::cout << std::endl;
  return total;
}

// Independent slow p^2 test via 128-bit double-and-add (never forms p^4).
static W slow_mul(W a,W b,W m) {
  W out=0;
  for(;b;b>>=1,a=(a+a)%m) if(b&1) out=(out+a)%m;
  return out;
}
static void lifts_control() {
  for(U p:{103418533ULL,438521581ULL,4294967311ULL,1000000000039ULL}) {
    require(prime(p),"test modulus not prime");
    PrimeSquare R{{p}};
    auto pack=[&](PrimeSquare::E t){return W(t.high)*p+t.low;};
    W modulus=W(p)*p;
    for(U k=1;k<300;++k) {
      PrimeSquare::E a{k*k%p,(p-k)%p}, b{(p-2*k)%p,(p-k*k)%p};
      require(pack(R.mul(a,b))==slow_mul(pack(a),pack(b),modulus),"p^2 product mismatch");
      require(slow_mul(pack(a),pack(R.inv(a)),modulus)==1,"p^2 inverse mismatch");
    }
  }
  // Actual irreducible relative binomial, synthetic polynomial. For p=193,
  // p has order 3 mod 7 and v_3(p^3-1)=2. A 63rd-root y with full
  // 3-part gives irreducible X^3-y over F_(193^3).
  const U p=193;
  PrimeField F{p};
  Cube<PrimeField> K{F,noncube(F)};
  auto y=cube_root_of_order(K,63);
  require(y[1] || y[2],"control needs a genuinely cubic base");
  PrimeSquare R{{p}};
  Cube<PrimeSquare> K2{R,K.cubic};
  Cube<PrimeSquare>::E y2={R.from(y[0]),R.from(y[1]),R.from(y[2])};
  // First synthetic polynomial: X^3 - y. Second: X^3 - y + p X^2.
  auto minus_y=K2.mul(K2.from(p*p-1),y2);
  for(bool depth:{false,true}) {
    auto col=column_horner(K2,3,y2,[&](auto emit) {
      emit(3,K2.from(1)); emit(2,K2.from(depth?p:0));
      emit(1,K2.from(0)); emit(0,minus_y);
    });
    require(col[0]==K2.from(0) && col[1]==K2.from(0) &&
            col[2]==K2.from(depth?p:0),"cubic-base remainder mismatch");
  }
}

static void controls() {
  // Independent direct DFT entries, including a mixed radix.
  for(U L:{1,3,7,9,21,27,49,63,147,189,441}) {
    U p=1+2*L;
    while(!prime(p) || p%21!=1) p+=2*L;
    if(L==1) p=43;
    PrimeField F{p};
    U w=find_root(F,L);
    std::vector<U> A(L),B(L),tmp(2*L);
    for(U i=0;i<L;++i) A[i]=(i*i+3*i+7)%p;
    dft_impl(F,A.data(),1,L,w,B.data(),tmp.data());
    for(U j=0;j<L;++j) require(B[j]==at(F,A,F.pow(w,j)),"DFT/Horner mismatch");
  }

  // Direct small finite-field polynomial division per eligible binomial,
  // rather than compressed row zero or a transform.
  U control_count=0;
  for(U n:{9,21,27,49,63,81,147,189,441}) {
    for(U p=43;p<3500;p+=42) {
      if(p<=n || !prime(p)) continue;
      PrimeField F{p};
      U L=std::gcd(n,p-1), w=find_root(F,L);
      auto actual=census(n,F,F,L,w);
      std::vector<Stationary> expected;
      for(U f:divisors(n/L)) for(U i=1;i<L;++i) {
        if ((f%3==0 && i%3==0) || (f%7==0 && i%7==0)) continue;
        U y=F.pow(w,i);
        std::vector<U> v(f,0);
        v[0]=1;
        U q=1;
        for(U k=1;k<=n;++k) {
          if(k%f==0) q=F.mul(q,y);
          v[k%f]=F.add(v[k%f],F.mul(F.inv(k),q));
        }
        if(std::all_of(v.begin(),v.end(),[](U x){return !x;})) expected.push_back({f,i});
      }
      require(actual==expected,"direct binomial/streamed masks mismatch");
      ++control_count;
    }
  }
  require(control_count>50,"insufficient small controls");
  lifts_control();
  struct Known { U p,z,q; };
  for(auto [p,z,q]:std::vector<Known>{{103418533,101661808,7641937},{438521581,244925164,45119055}}) {
    require(measure(1750329,p)==1,"known witness must have exactly one root");
    auto v=station_value(1750329,p,z);
    require(v.low==0 && v.high==q,"known p^2 digit mismatch");
  }
  std::cout << "PASS " << control_count << " exact direct stationary-mask controls" << std::endl;
}

int main(int argc,char**argv) {
  try {
    if(argc==1) controls();
    else if(argc==3 || argc==4) measure(std::stoull(argv[1]),std::stoull(argv[2]),
                                          argc==4 ? std::stoull(argv[3]) : 2000000);
    else throw std::runtime_error("usage: checker [n p [max-base]]");
  } catch (const std::exception& e) {
    std::cerr << e.what() << std::endl;
    return 1;
  }
}
