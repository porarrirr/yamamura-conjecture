// Exact early-digit search for v_p(H_m)>=2 at odd square m; integer arithmetic only.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using U=uint64_t;
using W=__uint128_t;
static U add(U a,U b,U m) { return ((W)a+b)%m; }
static U mul(U a,U b,U m) { return ((W)a*b)%m; }
static U sub(U a,U b,U m) { return a>=b?a-b:m-(b-a); }
static U isqrt(U n) {
  U lo=0,hi=1ULL<<32;
  while (hi-lo>1) { U mid=(lo+hi)/2; if(mid<=n/mid) lo=mid; else hi=mid; }
  return lo;
}
struct Result { U nodes=0,n2=0,full=0,sq1s=0,sq2s=0; std::vector<std::pair<U,U>> squares, depth_one; };
static Result inspect(unsigned p) {
  U p2=(U)p*p,p3=p2*p,p4=p3*p;
  std::vector<U> h(p),s(p),t(p),u(p);
  std::vector<int> first(p,-1),next(p,-1);
  u[1]=1;
  for (U j=2;j<p;++j) {
    U r=p4%j; assert(r);
    u[j]=p4-mul(p4/j,u[r],p4);
  }
  for (U j=0;j<p;++j) {
    if (j) {
      h[j]=add(h[j-1],u[j],p4);
      U a=mul(u[j]%p2,u[j]%p2,p2);
      s[j]=(s[j-1]+a)%p2;
      t[j]=(t[j-1]+(a%p)*(u[j]%p))%p;
    }
    next[j]=first[h[j]%p]; first[h[j]%p]=j;
  }
  assert(h.back()%p2==0);
  Result r;
  auto visit=[&](U n,U v) {
    assert(v%p==0); ++r.nodes;
    bool two=v%p2==0;
    if (two) ++r.n2;
    if (!(n&1) || n%p==0 || ((n&7)!=1)) return;
    U s=isqrt(n);
    if (s*s!=n) return;
    if (two) {++r.sq2s; r.squares.push_back({n,v});}
    else {++r.sq1s; r.depth_one.push_back({n,v});}
  };
  bool any3=false;
  for(int m=first[0];m>=1;m=next[m]) {
    visit(m,h[m]);
    U d=h[m]/p;
    U base=add(d,mul(h.back()%p3,(U)m*m,p3),p3);
    for(int j=first[(p-d%p)%p];j>=0;j=next[j]) {
      U v=add(base,h[j]%p3,p3);
      v=sub(v,mul((U)p*m,s[j],p3),p3);
      v=add(v,mul(mul(p2,(U)m*m,p3),t[j],p3),p3);
      U M=(U)p*m+j;
      visit(M,v);
      U D=v/p, coeff=(U)p*(M%p);
      for(int k=first[(p-D%p)%p];k>=0;k=next[k]) {
        any3=true;
        U w=sub(add(D,h[k]%p2,p2),mul(coeff,s[k]%p,p2),p2);
        visit((U)p*M+k,w);
      }
    }
  }
  r.full=!any3;  // No level-3 node, hence no descendants at all.
  return r;
}
int main(int argc,char** argv) {
  unsigned B=argc>1?std::stoul(argv[1]):16843;
  if (B<5||B>65521) return 2;
  std::vector<bool> prime(B+1,true);
  for (unsigned i=2;i*i<=B;++i) if(prime[i])
    for(unsigned j=i*i;j<=B;j+=i)prime[j]=false;
  std::vector<Result> out(B+1);
  #pragma omp parallel for schedule(dynamic,8)
  for (unsigned p=5;p<=B;++p) if(prime[p]) out[p]=inspect(p);
  U count=0,nodes=0,n2=0,full=0,sq1s=0,sq2s=0;
  for (unsigned p=5;p<=B;++p) if (prime[p]) {
    const auto& r=out[p]; ++count;nodes+=r.nodes;n2+=r.n2;full+=r.full;
    if(argc>2 && std::string(argv[2])=="--rows")
      std::cout<<"row "<<p<<" "<<r.nodes<<" "<<r.n2<<" "<<r.full<<"\n";
    sq1s+=r.sq1s;sq2s+=r.sq2s;
    for(auto [n,v]:r.depth_one) std::cout<<"depth1 p="<<p<<" m="<<n<<" residue="<<v<<std::endl;
    for(auto [n,v]:r.squares) std::cout<<"depth2_or_more p="<<p<<" m="<<n<<" residue="<<v<<std::endl;
  }
  std::cout<<"B="<<B<<" primes="<<count<<" nodes="<<nodes<<" depth2_or_more="<<n2
           <<" extinct_by_3="<<full<<" depth1_odd_squares="<<sq1s<<" depth2_odd_squares="<<sq2s<<std::endl;
}
