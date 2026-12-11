// Exact packed certificates, adapted from #640; dynamic rank for unresolved lanes.
// Compile with assertions enabled: g++ -O3 -std=c++17 -fopenmp this.cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <bitset>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=uint64_t;
using W=__uint128_t;
constexpr int Max=384;
using Vec=std::bitset<Max>;
using Triple=std::array<U,3>;

U power(U x,W e,U p){
  U y=1;
  for(;e;e>>=1,x=x*x%p)if(e&1)y=y*x%p;
  return y;
}
U isqrt(W n){
  U a=std::sqrt((long double)n);
  while(W(a)*a>n)--a;
  while(W(a+1)*(a+1)<=n)++a;
  return a;
}
W cube(U x){return W(x)*x*x;}
U icube(W n){
  U a=std::cbrt((long double)n);
  while(W(a)*a*a>n)--a;
  while(W(a+1)*(a+1)*(a+1)<=n)++a;
  return a;
}
std::vector<unsigned> sieve(unsigned b){
  std::vector<bool> c(b+1);
  std::vector<unsigned> z;
  for(unsigned j=2;j<=b;++j)if(!c[j]){
    z.push_back(j);
    if(j<=b/j)for(unsigned k=j*j;k<=b;k+=j)c[k]=true;
  }
  return z;
}
bool trial(U p,const std::vector<unsigned>& ps){
  assert(p>2);
  for(U v:ps){
    if(v*v>p)return true;
    if(p%v==0)return false;
  }
  assert(false);
  return false;
}
std::vector<std::pair<U,int>> factor(U d,const std::vector<unsigned>& ps){
  std::vector<std::pair<U,int>> f;
  for(U l:ps){
    if(l*l>d)break;
    if(d%l)continue;
    int v=0;
    do{d/=l;++v;}while(d%l==0);
    f.emplace_back(l,v);
  }
  if(d>1)f.emplace_back(d,1);
  return f;
}
struct Probe{
  U p,d,step;
  // 64 consecutive odd roots, with periodic padding.
  std::array<std::vector<U>,3> pat;
  void prepare(U lo){
    std::vector<bool> qr(p);
    for(U x=1;x<=(p-1)/2;++x)qr[x*x%p]=true;
    U x=1,inv=power(3,p-2,p);
    std::vector<bool> signs(d);
    for(U i=0;i<d;++i){
      U v=((p+1-x)%p)*inv%p;
      assert((v==0)==(i==0));
      signs[i]=(v!=0&&!qr[v]);
      x=x*(p-2)%p;
    }
    assert(x==1);
    for(auto &a:pat)a.assign((d+127)/64+1,0);
    U s=lo%d;
    for(U j=0;j<d+64;++j){
      U b=s*s%d;
      bool bit[3]={signs[s],signs[b],b==0};
      for(int t=0;t<3;++t)if(bit[t])pat[t][j/64]|=U(1)<<(j%64);
      s+=2;
      if(s>=d)s-=d;
    }
  }
  Triple word(U index)const{ return residue_word(index%d); }
  Triple residue_word(U j)const{
    U u=j/64, b=j%64;
    Triple out{};
    for(int t=0;t<3;++t){
      out[t]=pat[t][u]>>b;
      if(b)out[t]|=pat[t][u+1]<<(64-b);
    }
    return out;
  }
  Vec nuisance(const std::vector<U>& small)const{
    Vec n;
    for(unsigned i=0;i<small.size();++i){
      U v=power(small[i],(p-1)/2,p);
      assert(v==1||v==p-1);
      if(v==p-1)n.set(i);
    }
    return n;
  }
};
struct Elim{
  std::array<Vec,Max> v{},m{};
  int rank=0;
  bool add(Vec a,Vec &mask){
    for(int i=Max-1;i>=0;--i)if(a[i]){
      if(!v[i][i]){v[i]=a;m[i]=mask;++rank;return true;}
      a^=v[i];mask^=m[i];
    }
    return false;
  }
};
struct Layout{
  std::vector<Probe> ps;
  std::vector<Vec> nv;
  std::vector<std::vector<int>> dual;
  std::vector<U> small;
  int nuisanceRank=0;
  U countEligible=0;
};
Layout layout(W N,U lo,U cutoff,const std::vector<unsigned>& primes){
  Layout a;
  std::vector<Probe> pool;
  U lower=icube(7*N/12)+1,upper=icube(3*N/4);
  for(U p:primes){
    if(p<lower||p<=cutoff||p%8!=3)continue;
    if(p>upper)break;
    assert(trial(p,primes));
    assert(7*N/4<3*cube(p) && 2*cube(p)<=3*N/2 && W(p)*cube(p)>7*N/4);
    U d=(p-1)/2,r=p-2;
    assert(power(r,d,p)==1);
    auto fs=factor(d,primes);
    for(const auto& [l,v]:fs)while(d%l==0&&power(r,d/l,p)==1)d/=l;
    U step=1, recover=1;
    for(const auto& [l,v]:factor(d,primes)){
      assert(trial(l,primes));
      assert(power(r,d/l,p)!=1);
      for(int j=0;j<v;++j)recover*=l;
      for(int j=0;j<(v+1)/2;++j)step*=l;
    }
    assert(d>1 && recover==d && step*step%d==0);
    pool.push_back({p,d,step,{}});
  }
  std::sort(pool.begin(),pool.end(),[](const Probe& a,const Probe& b){
    return a.step!=b.step ? a.step>b.step : a.p<b.p;
  });
  a.countEligible=pool.size();
  for(U l:primes)if(l>2&&l<=cutoff)a.small.push_back(l);
  Elim E;
  for(auto &p:pool){
    int i=a.ps.size();
    assert(i<Max);
    Vec vec=p.nuisance(a.small), mask;
    mask.set(i);
    const bool independent=E.add(vec,mask);
    a.ps.push_back(std::move(p));
    a.nv.push_back(vec);
    if(!independent){
      Vec control;
      std::vector<int> support;
      for(int j=0;j<=i;++j)if(mask[j]){
        support.push_back(j);
        control^=a.nv[j];
      }
      assert(control.none()&&!support.empty());
      a.dual.push_back(std::move(support));
      if(a.dual.size()==72)break;
    }
  }
  a.nuisanceRank=E.rank;
  assert(a.nuisanceRank==int(a.small.size())&&a.dual.size()>=48);
  std::stable_sort(a.dual.begin(),a.dual.end(),[](const auto& a,const auto& b){return a.size()<b.size();});
  #pragma omp parallel for schedule(dynamic)
  for(unsigned i=0;i<a.ps.size();++i)a.ps[i].prepare(lo);
  return a;
}

// Independent direct Euler/rank check on the actual nonsingular rows.
bool exact_rank(const Layout& a,W n,U s,U index){
  Elim original, augmented;
  unsigned width=a.small.size();
  for(unsigned i=0;i<a.ps.size();++i){
    const auto& pr=a.ps[i];
    U p=pr.p,r=p-2,inv=power(3,p-2,p);
    const auto bits=pr.word(index);
    U ha=(p+1-power(r,s,p))%p*inv%p;
    U hb=(p+1-power(r,n,p))%p*inv%p;
    assert((hb==0)==bool(bits[2]&1));
    assert((hb==0)==(s%pr.step==0));
    if(hb==0)continue;
    assert(ha!=0);
    bool u=power(ha,(p-1)/2,p)==p-1, v=power(hb,(p-1)/2,p)==p-1;
    assert(u==bool(bits[0]&1)&&v==bool(bits[1]&1));
    Vec m;
    original.add(a.nv[i],m);
    Vec z=a.nv[i];
    z[width]=u;
    z[width+1]=v;
    augmented.add(z,m);
  }
  return augmented.rank-original.rank==2;
}
int main(int argc,char**argv){
  int first=argc>1?atoi(argv[1]):74,last=argc>2?atoi(argv[2]):75;
  U cutoff=argc>3?atoi(argv[3]):1999;
  assert(first>=53&&last<=75&&first<=last&&cutoff<=1999);
  auto primes=sieve(icube(3*(W(1)<<last)/4)+1);
  U total=0,passed=0,totalErased=0,totalFallback=0;
  for(int k=first;k<=last;++k){
    W N=W(1)<<k;
    U lo=(isqrt(3*N/2-1)+1)|1, hi=isqrt(7*N/4-1), count=(hi-lo)/2+1;
    const auto a=layout(N,lo,cutoff,primes);
    U hit=0,badX=~U(0),missing=0,erasedHit=0,fallback=0;
    constexpr U chunk=32*64;
    #pragma omp parallel for schedule(dynamic) reduction(+:hit,missing,erasedHit,fallback) reduction(min:badX)
    for(U base=0;base<count;base+=chunk){
      U len=std::min(chunk,count-base);
      std::vector<std::array<Triple,chunk/64>> probes(a.ps.size());
      for(unsigned i=0;i<a.ps.size();++i){
        const auto& probe=a.ps[i];
        U j=base%probe.d, step=64%probe.d;
        for(U w=0;w<(len+63)/64;++w){
          probes[i][w]=probe.residue_word(j);
          j+=step;
          if(j>=probe.d)j-=probe.d;
        }
      }
      for(U w=0;w<(len+63)/64;++w){
        U want=~U(0);
        if(len-64*w<64)want=(U(1)<<(len-64*w))-1;
        Triple good{};
        for(const auto& mask:a.dual){
          Triple b{};
          for(int j:mask){
            const auto& t=probes[j][w];
            b[0]^=t[0]; b[1]^=t[1]; b[2]|=t[2];
          }
          U v=~b[2]&want;
          good[0]|=v&b[0];good[1]|=v&b[1];good[2]|=v&(b[0]^b[1]);
          if((good[0]&good[1]&good[2])==want)break;
        }
        U chk=good[0]&good[1]&good[2];
        // Static dual masks can miss actual rank two after singular probes
        // are erased. Reconstruct every remaining lane directly and compare
        // the rank with and without the two packet coordinates.
        for(U gaps=want^chk;gaps;gaps&=gaps-1){
          ++fallback;
          unsigned b=__builtin_ctzll(gaps);
          U index=base+64*w+b,s=lo+2*index;
          if(exact_rank(a,W(s)*s,s,index)) chk|=U(1)<<b;
        }
        hit+=__builtin_popcountll(chk);
        U erased=0;
        for(unsigned i=0;i<a.ps.size();++i)erased|=probes[i][w][2];
        erasedHit+=__builtin_popcountll(chk&erased);
        if(chk!=want){
          missing+=__builtin_popcountll(want^chk);
          badX=std::min(badX,lo+2*(base+64*w+__builtin_ctzll(want^chk)));
        }
      }
    }
    std::cout<<k<<" "<<lo<<" "<<(lo+2*(count-1))<<" "<<count<<" "<<hit<<" "
             <<a.countEligible<<" "<<a.nuisanceRank<<" "<<a.dual.size()
             <<" miss "<<missing<<" first_failure "<<(missing?badX:0)<<" fallback "<<fallback<<" erased_success "<<erasedHit<<std::endl;
    if(hit==count){
      for(U j=0;j<count;j+=524287)assert(exact_rank(a,W(lo+2*j)*(lo+2*j),lo+2*j,j));
      assert(exact_rank(a,W(lo+2*(count-1))*(lo+2*(count-1)),lo+2*(count-1),count-1));
    }
    total+=count;passed+=hit;totalErased+=erasedHit;totalFallback+=fallback;
  }
  std::cout<<"TOTAL "<<total<<" "<<passed<<" fallback "<<totalFallback<<" erased_success "<<totalErased<<std::endl;
  return total!=passed;
}

