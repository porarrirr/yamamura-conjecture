// Exact finite-field count of local signs at 11 for prime square roots.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using P = std::vector<int>;
constexpr int p = 11;
int mod(int a) { int r = a%p; return r<0?r+p:r; }

std::vector<int> primes_in(int n) {
  std::vector<int> ts;
  for (int t=2; t<=n/t; ++t) if (!(n%t)) {
    ts.push_back(t);
    while (!(n%t)) n/=t;
  }
  if (n>1) ts.push_back(n);
  return ts;
}

struct Quotient {
  P f;
  int d, Q=1, xp;
  std::vector<int8_t> signs;
  int order=0;
  explicit Quotient(P poly) : f(std::move(poly)), d(int(f.size())-1) {
    assert(d>0 && d<=7 && f.back()==1);
    for(int i=0;i<d;++i) Q*=p;
    xp=d==1?mod(-f[0]):p;
  }
  int neg(int a) const {
    int z=0,e=1;
    for(int i=0;i<d;++i){z+=e*mod(-(a%p));a/=p;e*=p;}
    return z;
  }
  int minusOne(int a) const { return a%p ? a-1 : a+p-1; }
  int mulX(int a) const {
    int lim=Q/p, lead=a/lim, b=a%lim*p, z=0, e=1;
    for(int i=0;i<d;++i){z+=e*mod(b%p-lead*f[i]); b/=p; e*=p;}
    return z;
  }
  int mul(int a,int b) const {
    int x[7]={},y[7]={},z[13]={};
    for(int i=0;i<d;++i){x[i]=a%p;y[i]=b%p;a/=p;b/=p;}
    for(int i=0;i<d;++i) for(int j=0;j<d;++j)z[i+j]+=x[i]*y[j];
    for(int i=2*d-2;i>=d;--i) for(int j=0;j<d;++j)z[i-d+j]-=mod(z[i])*f[j];
    int ans=0;
    for(int i=d-1;i>=0;--i)ans=ans*p+mod(z[i]);
    return ans;
  }
  int power(int a,std::uint64_t k) const {
    int ret=1;
    while(k){ if(k&1)ret=mul(ret,a); k>>=1; if(k)a=mul(a,a); }
    return ret;
  }
  bool full_order(int a) const {
    if(power(a,Q-1)!=1)return false;
    for(int l:primes_in(Q-1)) if(power(a,(Q-1)/l)==1)return false;
    return true;
  }
  void init() {
    assert(xp!=0);
    // A checked element of order Q−1 proves the quotient is a field:
    // its Q−1 distinct powers exhaust all nonzero elements as units.
    int g=neg(xp);
    if(!full_order(g)) for(g=2;g<Q && !full_order(g);++g){}
    assert(g<Q && full_order(g));
    order=Q-1;
    for(int l:primes_in(order)) while(order%l==0 && power(xp,order/l)==1)order/=l;
    assert(power(xp,order)==1);
    for(int l:primes_in(order))assert(power(xp,order/l)!=1);
    if(xp==1) return; // G_{s^2}(1) = s^2, with positive character.
    std::vector<bool> square(Q,false);
    int u=1, gs=mul(g,g);
    for(int j=0;j<(Q-1)/2;++j){
      assert(!square[u]);
      square[u]=true;
      u=order==(Q-1)/2?mulX(u):mul(u,gs);
    }
    assert(u==1);
    bool den=square[minusOne(xp)];
    signs.resize(order);
    u=1;
    for(int j=0;j<order;++j){
      int num=minusOne(u);
      signs[j]=num ? (square[num]==den ? +1 : -1) : 0;
      u=mulX(u);
    }
    assert(u==1 && signs[0]==0 && signs[1]==1);
    // Independent small sample with binary Euler exponentiation.
    int denE=power(minusOne(xp),(Q-1)/2);
    for(int i=0;i<128;++i){
      int j=(100003LL*i+7)%order;
      int num=minusOne(power(xp,j)), e=power(num,(Q-1)/2);
      int c=e==0?0:e==denE?+1:-1;
      assert(signs[j]==c);
    }
  }
};

P mulPoly(P a, const P &b) {
  P z(a.size()+b.size()-1,0);
  for(std::size_t i=0;i<a.size();++i)for(std::size_t j=0;j<b.size();++j)
    z[i+j]=mod(z[i+j]+a[i]*b[j]);
  return z;
}

int main() {
  const std::vector<std::vector<P>> rows={
    {}, {}, {{2,1}}, {{8,1},{10,1}}, {{6,1},{8,10,1}},
    {{7,1},{7,1},{1,1,1}}, {{6,3,2,7,10,1}},
    {{1,1},{8,1},{10,1},{6,5,6,1}}, {{8,4,10,2,6,5,9,1}},
    {{2,1},{8,1},{4,5,3,5,10,9,1}},
    {{10,1},{1,1,1},{3,8,1},{1,10,1},{4,10,1}}
  };
  for(int m=1;m<=10;++m){
    int M=1;
    std::vector<Quotient> qs;
    P product{1}, expected(m,0);
    for(int j=1;j<=m;++j)for(int k=1;k<p;++k)if((j*k)%p==1)expected[j-1]=mod(m*k);
    for(auto& f: rows[m]){
      product=mulPoly(product,f);
      qs.emplace_back(f);
      qs.back().init();
      M=std::lcm(M,qs.back().order);
    }
    assert(product==expected);
    int plus=0,minus=0,zero=0;
    for(int r=0;r<M;++r)if(std::gcd(r,M)==1){
      int sign=1;
      for(auto& q:qs)if(q.order>1)sign*=q.signs[(std::int64_t(r)*r)%q.order];
      if(sign==1)++plus;else if(sign==-1)++minus;else ++zero;
    }
    assert(zero==0);
    std::cout<<m<<' '<<M<<' '<<plus<<' '<<minus<<' '<<zero<<" orders";
    for(auto& q:qs)std::cout<<' '<<q.order;
    std::cout<<'\n';
  }
}
