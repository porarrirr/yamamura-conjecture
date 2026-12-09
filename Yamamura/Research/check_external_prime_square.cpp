#include <iostream>
#include <cstdlib>
#include <string>
#include <vector>
#include <algorithm>
#include <cstdint>
using namespace std;
using Poly=vector<int>;
int P;
int pos(long long a){int r=a%P;return r<0?r+P:r;}
int pw(long long a,long long n){long long b=1;for(;n;n>>=1,a=a*a%P)if(n&1)b=b*a%P;return b;}
void clean(Poly &a){while(!a.empty() && !a.back())a.pop_back();}
Poly rem(Poly a,Poly const&b){
  if(b.empty())abort();
  int d=b.size()-1,bi=pw(b.back(),P-2);
  for(int k=int(a.size())-1;k>=d;k--){
    int t=1LL*a[k]*bi%P;
    if(t)for(int j=0;j<d;j++) a[k-d+j]=pos(a[k-d+j]-1LL*t*b[j]);
  }
  if(int(a.size())>d)a.resize(d);
  clean(a);return a;
}
Poly mul(Poly const &a, Poly const &b){
  if(a.empty()||b.empty())return {};
  vector<uint64_t> c(a.size()+b.size()-1);
  for(size_t i=0;i<a.size();i++)if(a[i])
    for(size_t j=0;j<b.size();j++)c[i+j]+=uint64_t(a[i])*b[j];
  Poly d(c.size()); transform(c.begin(),c.end(),d.begin(),[](uint64_t x){return x%P;});
  clean(d);return d;
}
Poly Xpow(int n,Poly const&H){
  Poly a={0,1},b={1};
  for(;n;n>>=1){
    if(n&1)b=rem(mul(b,a),H);
    if(n>1)a=rem(mul(a,a),H);
  }
  return b;
}
int resultant(Poly a,Poly b,int m,int n){
  int u=1;
  while(n>0){
    Poly r=rem(a,b);
    if(r.empty())return 0;
    int d=int(r.size())-1;
    u=1LL*u*pw(b.back(),m-d)%P;
    if((m*n)&1)u=(P-u)%P;
    a=move(b);b=move(r);m=n;n=d;
  }
  return 1LL*u*pw(b[0],m)%P;
}
int compressed(int n,Poly const&H){
  int m=H.size()-1;
  // Work modulo (X-1)H so the final quotient is exact, even when H(1)=0.
  Poly a=Xpow(n,mul(H,{P-1,1}));
  if(a.empty())abort();
  a[0]=pos(a[0]-1);
  if(a.size()==1)return 0;
  Poly r(a.size()-1);
  for(int i=int(a.size())-1;i>0;i--){r[i-1]=a[i];a[i-1]=pos(a[i-1]+a[i]);}
  if(a[0]!=0)abort();
  clean(r);
  if(r.empty())return 0;
  int d=r.size()-1;
  return 1LL*pw(H.back(),n-1-d)*resultant(H,r,m,d)%P;
}
// Independent geometry remainder: invert X-1 mod H when H(1) != 0.
int via_inverse(int n,Poly const&H){
  int sum=0;
  for(auto c:H)sum=pos(sum+c);
  if(!sum)return -1;
  Poly a=H;
  a[0]=pos(a[0]-sum);
  Poly divisor(a.size()-1);
  for(int i=int(a.size())-1;i>0;i--){divisor[i-1]=a[i];a[i-1]=pos(a[i-1]+a[i]);}
  if(a[0])abort();
  int v=pos(-pw(sum,P-2));
  for(int &c:divisor)c=1LL*c*v%P;
  Poly b=Xpow(n,H);
  if(b.empty())b={0};
  b[0]=pos(b[0]-1);clean(b);
  Poly r=rem(mul(b,divisor),H);
  if(r.empty())return 0;
  int m=H.size()-1,d=r.size()-1;
  return 1LL*pw(H.back(),n-1-d)*resultant(H,r,m,d)%P;
}
struct Row { int p=0, m=0, total=0, lower=0, upper=0; };
bool prime(int n){for(int d=2;d*d<=n;d++)if(n%d==0)return false;return n>1;}
Row inspect(int q, int p, bool direct=false, bool verify_small=false) {
  int n=q*q; P=p; int m=n/p;
  Poly h(m+1);
  for(int i=1;i<=m;i++)h[i]=pw(i,P-2);
  int u=compressed(n,h),lo=compressed(q,h);
  if(direct){
    if(u!=resultant(Poly(n,1),h,n-1,m)||lo!=resultant(Poly(q,1),h,q-1,m))abort();
  }
  if(verify_small || q==7103) {
    int x=via_inverse(n,h),y=via_inverse(q,h);
    if((x!=-1&&x!=u)||(y!=-1&&y!=lo))abort();
    if(q==7103&&(x<0||y<0))abort();
  }
  return {p,m,u,lo,lo ? pos(1LL*u*pw(lo,P-2)) : -1};
}
bool hard(int n){
  int a=1;
  while(2*a<=n)a*=2;
  return 6LL*a<=4LL*n&&4LL*n<7LL*a;
}
Row find_witness(int q, int limit) {
  for(int p=q+1;p<limit;p++)if(prime(p)){
    Row r=inspect(q,p,false,true);
    if(pw(r.total,(p-1)/2)==p-1)return r;
  }
  return {};
}
int main(){
  int nchecked=0;
  for(int q:{5,7,11,13,17,29,41})for(int p=q+1;p<2*q;p++)if(prime(p)){
    inspect(q,p,true,true);nchecked++;
  }
  std::vector<int> no;
  int hard_checked=0;
  for(int q=3;q<=700;q++)if(prime(q)&&hard(q*q)){
    Row r=find_witness(q,2*q);
    if(!r.p)no.push_back(q);
    hard_checked++;
  }
  if(hard_checked!=33||no!=std::vector<int>{7})abort();
  if(inspect(7,11).total!=5||inspect(7,13).total!=1)abort();
  Row r=inspect(7103,7109,false,true);
  if(!(prime(7103)&&prime(7109)&&hard(7103*7103)&&r.m==7097&&r.total==902&&
    r.lower==6221&&r.upper==2865&&pw(r.total,(r.p-1)/2)==r.p-1&&
    pw(r.lower,(r.p-1)/2)==r.p-1&&pw(r.upper,(r.p-1)/2)==1))abort();
  cout<<"direct small resultant cross-checks: "<<nchecked<<"\n";
  cout<<"hard prime roots through 700: "<<hard_checked<<"; only no unit nonresidue: q=7\n";
  cout<<"q=7103, p=7109, m=7097: total=902 lower=6221 upper=2865; characters -,-,+\n";
}
