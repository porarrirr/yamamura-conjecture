// Exact strict-Q3 Band-2 certificate using 128 projections per degree.
// g++ -O3 -std=c++17 -fopenmp this_file.cpp -o /tmp/q3
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U = uint64_t;
using W = __uint128_t;
U mul(U a,U b,U p){return W(a)*b%p;}
U powm(U a,U n,U p){
  U b=1;
  for(;n;n>>=1,a=mul(a,a,p))if(n&1)b=mul(b,a,p);
  return b;
}
U isqrt(U n){
  U t=std::sqrt((long double)n);
  while(W(t)*t>n)--t;
  while(W(t+1)*(t+1)<=n)++t;
  return t;
}
U ceilroot(U n){U t=isqrt(n);return t+(t*t<n);}
bool filter(U n){
  if(n<2)return false;
  for(U a:{2,3,5,7,11,13,17,19,23,29,31,37}){
    if(n==a)return true;
    if(n%a==0)return false;
    U d=n-1;
    int e=__builtin_ctzll(d);
    d>>=e;
    U z=powm(a,d,n);
    if(z==1 || z==n-1)continue;
    for(int i=1;i<e && z!=n-1;++i)z=mul(z,z,n);
    if(z!=n-1)return false;
  }
  return true;
}
std::vector<unsigned> sieve(unsigned n){
  std::vector<bool> comp(n+1);
  std::vector<unsigned> out;
  for(unsigned i=2;i<=n;++i)if(!comp[i]){
    out.push_back(i);
    if(i<=n/i)for(unsigned j=i*i;j<=n;j+=i)comp[j]=true;
  }
  return out;
}
bool trial(U n,const std::vector<unsigned>& primes){
  if(n<2)return false;
  for(U p:primes){
    if(p*p>n)return true;
    if(n%p==0)return false;
  }
  return true;
}
int jbit(U a,U p){
  int v=0;
  while(a){
    int t=__builtin_ctzll(a);
    a>>=t;
    if((t&1) && ((p&7)==3 || (p&7)==5))v^=1;
    if((a&3)==3 && (p&3)==3)v^=1;
    U b=p%a;
    p=a;
    a=b;
  }
  assert(p==1);
  return v;
}
struct Span{
  std::array<W,128> basis{};
  int rank=0;
  static int top(W x){
    U high=x>>64;
    return high?127-__builtin_clzll(high):63-__builtin_clzll(U(x));
  }
  W reduce(W x)const{
    W r=0;
    while(x){
      int j=top(x);
      if(basis[j])x^=basis[j];
      else {W bit=W(1)<<j; r|=bit;x^=bit;}
    }
    return r;
  }
  bool add(W x){
    x=reduce(x);
    if(!x)return false;
    basis[top(x)]=x;
    ++rank;
    return true;
  }
};
struct Pair{W a=0,b=0;};
int main(int argc,char** argv){
  int first=argc>1?atoi(argv[1]):26,last=argc>2?atoi(argv[2]):46;
  unsigned cutoff=argc>3?atoi(argv[3]):499;
  assert(22<=first && first<=last && last<=52 && cutoff<=677);
  auto primes=sieve(isqrt((U(3)<<last)/4)+1);
  U total=0,total_full=0,total_rank=0;
  for(int k=first;k<=last;++k){
    U N=U(1)<<k, lo=ceilroot(3*N/2)|1, hi=isqrt(7*N/4-1);
    assert(hi>=lo);
    U len=(hi-lo)/2+1;
    std::array<U,128> ps{};
    U d=7*N/24;
    d+=1+4-(d&3);
    for(U &p:ps){
      for(;;d+=4){
        p=2*d+1;
        assert(7*N/4<3*p && 2*p<=3*N/2 && W(p)*p>7*N/4);
        if(filter(d)&&filter(p)&&trial(d,primes)&&trial(p,primes))break;
      }
      assert(d>hi && (p&7)==3 && powm(p-2,d,p)==1 && p>3);
      d+=4;
    }
    Span V;
    std::vector<U> small;
    for(U l:primes)if(l<=cutoff && l!=2){
      W v=0;
      for(int i=0;i<128;++i)v|=W(jbit(l,ps[i]))<<i;
      V.add(v);
      small.push_back(l);
    }
    std::vector<Pair> rows(len);
    // Blocks written by disjoint workers, so an interrupted job never
    // masquerades as a completed block. Jump in at i=start independently.
    #pragma omp parallel for schedule(static)
    for(U start=0;start<len;start+=4096){
      U end=std::min(start+4096,len);
      U s0=lo+2*start;
      for(int t=0;t<128;++t){
        U p=ps[t], r=p-2;
        W mask=W(1)<<t;
        U x=powm(r,s0,p), y=powm(r,s0*s0,p), z=powm(r,4*(s0+1),p);
        int offset=jbit(3,p);
        for(U i=start;i<end;++i){
          assert(x!=1&&y!=1);
          int a=jbit((p+1-x)%p,p)^offset;
          int b=jbit((p+1-y)%p,p)^offset;
          if(a)rows[i].a|=mask;
          if(b)rows[i].b|=mask;
          if(i==start||i+1==end){
            U s=lo+2*i;
            U inv3=powm(3,p-2,p);
            U af=mul((p+1-powm(r,s,p))%p,inv3,p);
            U bf=mul((p+1-powm(r,s*s,p))%p,inv3,p);
            assert(powm(af,(p-1)/2,p)==(a?p-1:1));
            assert(powm(bf,(p-1)/2,p)==(b?p-1:1));
          }
          x=(4*x)%p;
          y=mul(y,z,p);
          z=(256*z)%p;
        }
      }
    }
    U full=0,rank=0,digest=0xcbf29ce484222325ULL,first_miss=0;
    for(U i=0;i<len;++i){
      W a=V.reduce(rows[i].a),b=V.reduce(rows[i].b);
      full+=(b!=0);
      rank+=(a!=0&&b!=0&&a!=b);
      if(!first_miss && (!a||!b||a==b))first_miss=lo+2*i;
      for(U z:{U(rows[i].a),U(rows[i].a>>64),U(rows[i].b),U(rows[i].b>>64)})digest=(digest^z)*0x100000001b3ULL;
      if(i%4093==0 || i+1==len){
        // Independent row-span elimination, not the column quotient above.
        Span rowBasis;
        int width=int(small.size());
        for(int j=0;j<128;++j){
          W rv=0;
          for(int l=0;l<width;++l)rv|=W(jbit(small[l],ps[j]))<<l;
          rowBasis.add(rv | (((rows[i].a>>j)&1)<<width) | (((rows[i].b>>j)&1)<<(width+1)));
        }
        assert(rowBasis.rank==V.rank+(a!=0)+(b!=0&&b!=a));
      }
    }
    total+=len;total_full+=full;total_rank+=rank;
    std::cout<<k<<" "<<lo<<" "<<hi<<" "<<len<<" "<<V.rank<<" "<<full<<" "<<rank
      <<" "<<ps.front()<<" "<<ps.back()<<" "<<first_miss<<" "<<std::hex<<digest<<std::dec<<std::endl;
  }
  std::cout<<"TOTAL "<<total<<" "<<total_full<<" "<<total_rank<<std::endl;
  return !(total==total_full&&total==total_rank);
}

