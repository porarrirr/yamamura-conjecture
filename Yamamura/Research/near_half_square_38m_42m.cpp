#include <cstdint>
#include <iostream>
#include <string>
using U=uint64_t;using W=__uint128_t;
U mul(U a,U b,U m){return W(a)*b%m;}
U power(U a,U e,U m){U r=1;for(;e;e>>=1,a=mul(a,a,m))if(e&1)r=mul(r,a,m);return r;}
bool prime(U n){if(n<2)return false;for(U q:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})if(n%q==0)return n==q;U d=n-1;unsigned t=0;while(!(d&1)){d>>=1;++t;}for(U a:{2,325,9375,28178,450775,9780504,1795265022}){if(a%n==0)continue;U x=power(a%n,d,n);if(x==1||x==n-1)continue;bool pass=false;for(unsigned j=1;j<t;++j){x=mul(x,x,n);if(x==n-1){pass=true;break;}}if(!pass)return false;}return true;}
int main(int argc,char**argv){if(argc!=3)return 2;U lo=std::stoull(argv[1]),hi=std::stoull(argv[2]);if(lo<7||lo>hi||!(lo&1)||!(hi&1)||hi>2000000000ULL)return 2;U roots=0,primes=0,zeros=0,maxk=0,maxs=0,maxp=0,maxtrials=0,maxts=0,miss=0;for(U s=lo;s<=hi;s+=2){U n=s*s,trials=0;bool found=false;for(U k=3;3*k<n;k+=4){U p=(n-k)/2;if(!prime(p))continue;++trials;++primes;U z=mul(3,(power(2,k+2,p)+1)%p,p);if(z==0){++zeros;continue;}if(power(z,(p-1)/2,p)!=p-1)continue;found=true;if(k>maxk){maxk=k;maxs=s;maxp=p;}if(trials>maxtrials){maxtrials=trials;maxts=s;}break;}++roots;if(!found){++miss;std::cout<<"MISS "<<s<<'\n';}}std::cout<<"roots="<<roots<<" prime_trials="<<primes<<" singular="<<zeros<<" misses="<<miss<<" max_offset="<<maxk<<" max_offset_root="<<maxs<<" max_offset_prime="<<maxp<<" max_trials="<<maxtrials<<" max_trials_root="<<maxts<<'\n';return miss?1:0;}
