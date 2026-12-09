#include <cassert>
#include <cstdio>
#include <numeric>
#include <vector>
using I=long long; using W=__int128_t;
I mod(W a,I p){I r=a%p; return r<0?r+p:r;}
I power(I a,I e,I p){I v=1;a=mod(a,p);for(;e;e>>=1,a=mod((W)a*a,p))if(e&1)v=mod((W)v*a,p);return v;}
I inverse(I a,I p){I b=p,x=1,y=0;while(b){I q=a/b,r=a%b; a=b;b=r;I z=x-q*y;x=y;y=z;}assert(a==1);return mod(x,p);}
int main(){for(auto v:std::vector<std::vector<I>>{{127449,254899,2,2,118674},{1750329,7001317,4,6,4642727}}){I n=v[0],p=v[1],k=v[2],g=v[3],want=v[4],P=p*p,w=power(g,k,p),h=power(g,n,p);assert(p==k*n+1);for(I j=2;j*j<=p;j++)assert(p%j);assert(power(w,n,p)==1);I d=n;for(I j=2;j*j<=d;j++)if(d%j==0){assert(power(w,n/j,p)!=1);while(d%j==0)d/=j;}if(d>1)assert(power(w,n/d,p)!=1);assert(power(h,k/2,p)==p-1);I unit=n,y=1;int zc=0,prim=0;auto horner=[&](I a){I b=0;for(I j=n;j>=1;j--)b=mod((W)b*a+inverse(j,P),P);return mod((W)b*a+1,P);};for(I j=1;j<n;j++){y=mod((W)y*g,p);I sum=k,t=y;for(I r=0;r<k/2;r++,t=mod((W)t*h,p)){sum=mod((W)sum-power(1-t,p,P)-power(1+t,p,P),P);}assert(sum%p==0);I f=(1+sum/p)%p;if(!f){I x=power(y,k,p),a=horner(x);assert(a&&a%p==0&&a==horner(x+p));f=a/p;I order=n/std::gcd(n,j);printf("n=%lld p=%lld j=%lld x=%lld order=%lld lift=%lld\n",n,p,j,x,order,f);zc++;prim+=order==n;}unit=mod((W)unit*f,p);}assert(zc==2&&prim==1&&unit==want&&power(unit,(p-1)/2,p)==1);printf("unit=%lld\n",unit);}}
