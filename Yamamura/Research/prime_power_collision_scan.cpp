#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using ll=long long;
using i128=__int128_t;
ll powmod(ll a,ll b,ll p){ll z=1;for(;b;b>>=1,a=(i128)a*a%p)if(b&1)z=(i128)z*a%p;return z;}
vector<int> dft(const vector<int>& a,int q,int w,int p){int n=a.size();if(n==1)return a;int d=n/q;vector<vector<int>> sub(q);for(int j=0;j<q;j++){vector<int>b(d);for(int k=0;k<d;k++)b[k]=a[j+q*k];sub[j]=dft(b,q,powmod(w,q,p),p);}vector<int>out(n);ll x=1;for(int k=0;k<n;k++){ll y=0;for(int j=q-1;j>=0;j--)y=(y*x+sub[j][k%d])%p;out[k]=y;x=x*w%p;}return out;}
ll stationary(int n,int p,int z,const vector<int>&inv){ll pp=(ll)p*p;ll s=0;for(int k=n;k>=1;k--){ll v=inv[k];ll u=(i128)v*(2-(ll)k*v)%pp;if(u<0)u+=pp;s=((i128)s*z+u)%pp;}return ((i128)s*z+1)%pp;}
int main(int argc,char**argv){int P=argc>1?atoi(argv[1]):5000000,N=argc>2?atoi(argv[2]):100000;assert(P>=3&&P<=100000000&&N>=9&&N<=P);vector<bool>prime(P+1,true);prime[0]=prime[1]=false;for(int i=2;(ll)i*i<=P;i++)if(prime[i])for(int j=i*i;j<=P;j+=i)prime[j]=false;ll pairs=0,lower=0,collisions=0,exact=0,ambiguous=0, degrees=0;for(int q=3;q*q<=N;q+=2)if(prime[q])for(ll nn=(ll)q*q;nn<=N;nn*=q*q){int n=nn,d=n/q;degrees++;for(int p=2*n+1;p<=P;p+=2*n)if(prime[p]){pairs++;int w=1;for(int b=2;powmod(w,d,p)==1;b++)w=powmod(b,(p-1)/n,p);vector<int>iv(n+1),a(n),small(d);iv[1]=1;a[0]=1;for(int j=1;j<=n;j++){if(j>1)iv[j]=p-(ll)(p/j)*iv[p%j]%p;a[j%n]=(a[j%n]+iv[j])%p;}for(int j=0;j<n;j++)small[j%d]=((ll)small[j%d]+a[j])%p;auto v=dft(small,q,powmod(w,q,p),p);bool hit=false;for(int k=1;k<d;k++)hit|=v[k]==0;if(!hit)continue;lower++;auto all=dft(a,q,w,p);int prim=0,impr=0;for(int k=1;k<n;k++)if(all[k]==0){if(k%q)prim++;else impr++;}assert(impr>0);if(!prim)continue;collisions++;cout<<"collision n="<<n<<" q="<<q<<" p="<<p<<" w="<<w<<" primitive="<<prim<<" imprimitive="<<impr;bool deep=false;ll z=w;for(int k=1;k<n;k++,z=z*w%p)if(all[k]==0){ll t=stationary(n,p,z,iv);assert(t%p==0);deep|=t==0;cout<<" ("<<k<<","<<z<<","<<t/p<<")";}if(deep)ambiguous++;else if((prim%2)&&(impr%2))exact++;cout<<"\n"<<flush;}}
cout<<"degrees="<<degrees<<" pairs="<<pairs<<" lower_hits="<<lower<<" collisions="<<collisions<<" exact_odd_odd="<<exact<<" deep="<<ambiguous<<"\n";}
