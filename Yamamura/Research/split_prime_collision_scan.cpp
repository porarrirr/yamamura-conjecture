#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <chrono>
using namespace std;
using u64=uint64_t;using u128=__uint128_t;
u64 mul(u64 a,u64 b,u64 m){return (u128)a*b%m;}
u64 pw(u64 a,u64 b,u64 m){u64 r=1;for(;b;b>>=1,a=mul(a,a,m))if(b&1)r=mul(r,a,m);return r;}
vector<u64> invs(int n,u64 m){vector<u64> a(n+1);a[1]=1;for(int i=2;i<=n;i++)a[i]=m-mul(m/i,a[m%i],m);return a;}
// Mixed-radix decimation in time. Powers from global primitive n-th root.
void dft(const vector<u64>&a,vector<u64>&out,int off,int stride,int len,int q,const vector<u64>&w,u64 p){
 if(len==1){out[0]=a[off];return;}
 q=3;while(len%q)q+=2; int m=len/q,N=w.size();vector<vector<u64>> b(q,vector<u64>(m));
 for(int r=0;r<q;r++)dft(a,b[r],off+r*stride,stride*q,m,q,w,p);
 for(int k=0;k<len;k++){u64 z=0;for(int r=0;r<q;r++)z=(z+mul(b[r][k%m],w[(u64)k*r*(N/len)%N],p))%p;out[k]=z;}
}
u64 eval(int n,u64 z,u64 p2,const vector<u64>&iv){u64 v=iv[n];for(int j=n-1;j>=1;j--)v=(mul(v,z,p2)+iv[j])%p2;return (mul(v,z,p2)+1)%p2;}
int main(int argc,char**argv){int B=argc>1?stoi(argv[1]):2000000, nmax=argc>2?stoi(argv[2]):3000;vector<bool> prime(B+1,true);prime[0]=prime[1]=false;for(int i=2;(long long)i*i<=B;i++)if(prime[i])for(int j=i*i;j<=B;j+=i)prime[j]=false;
long long pairs=0,zeros=0,collisions=0,oddw=0,deep=0,naive=0;for(int t=3;t*t<=nmax;t+=2){int n=t*t;int q=3;while(n%q)q+=2;int found=0;for(int p=2*n+1;p<=min(B,200*n);p+=2*n)if(prime[p]){
 ++pairs;u64 root=0;for(int g=2;!root;g++){u64 w=pw(g,(p-1)/n,p);bool ok=true;int a=n;for(int h=3;h*h<=a;h+=2)if(a%h==0){if(pw(w,n/h,p)==1)ok=false;while(a%h==0)a/=h;}if(a>1&&pw(w,n/a,p)==1)ok=false;if(ok)root=w;}vector<u64>w(n,1);for(int i=1;i<n;i++)w[i]=mul(w[i-1],root,p);auto a=invs(n,p);a[0]=(1+a[n])%p;a.resize(n);vector<u64>b(n);dft(a,b,0,1,n,q,w,p);
 if((pairs%1000==1)||p==2*n+1){for(int j=0;j<n;j+=max(1,n/11)){u64 v=0;for(int k=n-1;k>=0;k--)v=(mul(v,w[j],p)+a[k])%p;assert(v==b[j]);naive++;}}
 vector<int> hits;int prim=0,imp=0;for(int j=1;j<n;j++)if(b[j]==0){hits.push_back(j);if(gcd(j,n)==1)prim++;else imp++;}if(hits.empty())continue;zeros+=hits.size();auto iv=invs(n,(u64)p*p);bool simple=true;for(int j:hits){u64 v=eval(n,w[j],(u64)p*p,iv);assert(v%p==0);if(v==0){simple=false;deep++;}}
 if(prim&&imp){collisions++;cout<<"COLLISION n="<<n<<" p="<<p<<" root="<<root<<" primitive="<<prim<<" imprimitive="<<imp<<" simple="<<simple<<" j=";for(int j:hits)cout<<j<<",";cout<<endl;}
 if(simple&&hits.size()%2){oddw++;if(!found++){cout<<"WITNESS n="<<n<<" p="<<p<<" root="<<root<<" primitive="<<prim<<" imprimitive="<<imp<<" j=";for(int j:hits)cout<<j<<",";cout<<endl;}}
 }
 cout<<"DONE n="<<n<<" odd_witnesses="<<found<<endl;}
 cout<<"pairs="<<pairs<<" zeros="<<zeros<<" collisions="<<collisions<<" oddw="<<oddw<<" deep="<<deep<<" naive="<<naive<<endl;
}
