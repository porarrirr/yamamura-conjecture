#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <array>
using U=uint64_t; using W=__uint128_t;
U mul(U a,U b,U p){return (W)a*b%p;}
U pw(U a,U b,U p){U r=1;while(b){if(b&1)r=mul(r,a,p);a=mul(a,a,p);b>>=1;}return r;}
bool prime(U p){if(p<2)return false;for(U a:{2,3,5,7,11,13,17,19,23,29,31,37})if(p%a==0)return p==a;U d=p-1;int s=0;while(!(d&1)){d>>=1;++s;}for(U a:{2,3,5,7,11,13,17}){if(a>=p)continue;U x=pw(a,d,p);if(x==1||x==p-1)continue;bool ok=false;for(int j=1;j<s;j++){x=mul(x,x,p);if(x==p-1){ok=true;break;}}if(!ok)return false;}return true;}
int main(int argc,char**argv){U hi=argc>1?std::strtoull(argv[1],nullptr,10):100001,lo=argc>2?std::strtoull(argv[2],nullptr,10):7;if(hi>10000001||lo<7||lo%2==0)return 2;U count=0,maxk=0,maxs=0,maxp=0,maxtr=0,maxtrs=0;for(U s=lo;s<=hi;s+=2){U n=s*s;U p=n/2;if(!(p&1))--p;U tries=0;bool found=false;for(;p>n/3;p-=2){if(!prime(p))continue;++tries;U k=n-2*p;U v=mul(3,(pw(2,k+2,p)+1)%p,p);if(pw(v,(p-1)/2,p)==p-1){if(pw(2,k+2,p)!=pw(2,n,p))return 3;found=true;++count;if(k>maxk){maxk=k;maxs=s;maxp=p;}if(tries>maxtr){maxtr=tries;maxtrs=s;}break;}}if(!found){std::cout<<"SURVIVOR "<<s<<"\n";return 1;}}std::cout<<"roots "<<lo<<".."<<hi<<" count="<<count<<" max_k="<<maxk<<" s="<<maxs<<" p="<<maxp<<" max_prime_trials="<<maxtr<<" s="<<maxtrs<<"\n";}
