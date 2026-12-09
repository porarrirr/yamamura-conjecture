#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <algorithm>
using U=uint64_t;
U powmod(U a,U e,U p){U x=1;for(;e;e>>=1,a=a*a%p)if(e&1)x=x*a%p;return x;}
int main(int argc,char**argv){
 U lo=argc>1?std::stoull(argv[1]):3,hi=argc>2?std::stoull(argv[2]):100000001;
 if(lo<3||lo>hi||hi>100000001||lo%2==0||hi%2==0)return 2;
 // All products fit uint64_t for these bounds; p<=hi/sqrt(2).
 U lim=0,a=hi;while(lim<a){U m=(lim+a+1)/2;if(2*m*m<=hi*hi)lim=m;else a=m-1;}
 std::vector<bool> composite(lim+1);std::vector<unsigned> ps;
 for(U i=2;i<=lim;++i)if(!composite[i]){if(i>=5)ps.push_back(i);if(i*i<=lim)for(U j=i*i;j<=lim;j+=i)composite[j]=true;}
 U checked=0,fail=0,queries=0,maxtries=0,maxp=0,zeros=0,worst=0,hash=14695981039346656037ULL;
 size_t top=0;
 for(U s=lo;s<=hi;s+=2){U n=s*s;while(top<ps.size()&&2*U(ps[top])*ps[top]<=n)++top;
  U tries=0,pick=0;for(size_t j=top;j>0;){U p=ps[--j];if(3*p*p<=n)break;++queries;++tries;
   U v=3*(powmod(2,n%(p-1),p)+1)%p;
   if(v==0)++zeros;else if(powmod(v,(p-1)/2,p)==p-1){pick=p;break;}}
  ++checked;if(!pick){++fail;std::cout<<"survivor "<<s<<'\n';}else{maxp=std::max(maxp,pick);if(tries>maxtries){maxtries=tries;worst=s;}}
  hash=(hash^s)*1099511628211ULL;hash=(hash^pick)*1099511628211ULL;
 }
 std::cout<<"lo="<<lo<<" hi="<<hi<<" checked="<<checked<<" survivors="<<fail<<" queries="<<queries<<" zeros="<<zeros<<" maxtries="<<maxtries<<" worst="<<worst<<" maxp="<<maxp<<" hash="<<hash<<'\n';
}
