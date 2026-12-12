#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
using I=long long; using W=__int128;
I pw(I a,I e,I p){I u=1;for(;e;e>>=1,a=(W)a*a%p)if(e&1)u=(W)u*a%p;return u;}
int main(int argc,char**argv){
 I Q=argc>1?std::atoll(argv[1]):100000;
 bool onlyQ3=argc>2&&std::atoi(argv[2]);
 assert(Q>=7 && Q<=2000000);
 std::vector<char> m(Q+1);
 I tests=0,qct=0,first=0,hits=0;
 std::vector<I> small;
 for(I q=2;q<=Q;++q)if(!m[q]){
  if(q*q<=Q)for(I j=q*q;j<=Q;j+=q)m[j]=1;
  small.push_back(q);
  if(q<=3)continue;
  I n=q*q,M=1;while(2*M<=n)M*=2;
  if(onlyQ3&&!(6*M<4*n&&4*n<7*M))continue;
  ++qct;
  I k=std::max<I>(2,(n/4-1)/q);
  if(k&1)++k;
  for(I p=k*q+1;3*p<=n;p+=2*q){
   if(4*p<=n)continue;
   ++tests;
   if(pw(3,q,p)!=1)continue;
   bool isp=true;
   for(I d:small){if(d*d>p)break;if(p%d==0){isp=false;break;}}
   if(!isp)continue;
   ++first;
   using Pair=std::array<I,2>;
   I c=p-3,d=(p-3)/2; // X^2 = -3 - (3/2)X, since p odd.
   auto mul=[=](Pair a,Pair b){
    I bd=(W)a[1]*b[1]%p;
    return Pair{I(((W)a[0]*b[0]+(W)c*bd)%p),
                I(((W)a[0]*b[1]+(W)a[1]*b[0]+(W)d*bd)%p)};
   };
   Pair A{0,1},B{1,0};
   for(I e=q;e;e>>=1,A=mul(A,A))if(e&1)B=mul(B,A);
   if(B[0]==1&&B[1]==0){++hits;std::printf("collision q=%lld p=%lld\n",q,p);std::fflush(stdout);}
  }
 }
 std::printf("q=%lld interval candidates=%lld ord-filter primes=%lld double contacts=%lld\n",qct,tests,first,hits);
}
