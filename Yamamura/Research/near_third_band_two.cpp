#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <algorithm>
using U=uint64_t; using W=__uint128_t;
U mul(U a,U b,U p){return W(a)*b%p;}
U pw(U a,U e,U p){U z=1;for(;e;e>>=1,a=mul(a,a,p))if(e&1)z=mul(z,a,p);return z;}
bool prime(U n){if(n<2)return false;for(U p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%p==0)return n==p;}U d=n-1,s=0;while(!(d&1)){d>>=1;++s;}for(U a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){if(a%n==0)continue;U x=pw(a%n,d,n);if(x==1||x==n-1)continue;bool ok=false;for(U j=1;j<s;++j){x=mul(x,x,n);if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
int main(int argc,char**argv){assert(argc==3);U lo=strtoull(argv[1],0,10),hi=strtoull(argv[2],0,10);assert(lo>=5&&lo%2&&hi%2&&lo<=hi&&hi<=1000000000);U trials=0,zeros=0,miss=0,maxk=0,maxtrial=0,ms=0,mp=0;for(U s=lo;s<=hi;s+=2){U n=s*s,p=n/3+1;if(!(p&1))++p;U t=0;bool hit=false;for(;2*p<=n;p+=2){if(!prime(p))continue; ++trials;++t;U k=3*p-n; // even positive, k=2 for the first prime in some classes
U v;if(k<3){v=mul(3,(pw(2,3-k,p)+1)%p,p);}else{U z=pw(2,k-3,p);v=mul(mul(3,z,p),(z+1)%p,p);} // ratio to 3(2^n+1) is square z^2
U chi=pw(v,(p-1)/2,p);if(chi==0)++zeros;if(chi==p-1){hit=true;if(k>maxk){maxk=k;ms=s;mp=p;}maxtrial=std::max(maxtrial,t);if(s==lo||s==hi||s%10001==0)printf("sample %llu %llu %llu %llu\n",(unsigned long long)s,(unsigned long long)p,(unsigned long long)k,(unsigned long long)v);break;}}if(!hit){++miss;printf("MISS %llu\n",(unsigned long long)s);}}printf("range %llu %llu trials %llu zeros %llu misses %llu maxoffset %llu root %llu prime %llu maxtrials %llu\n",(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)trials,(unsigned long long)zeros,(unsigned long long)miss,(unsigned long long)maxk,(unsigned long long)ms,(unsigned long long)mp,(unsigned long long)maxtrial);return miss!=0;}
