#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <algorithm>
using U=uint64_t; using W=__uint128_t;
U mul(U a,U b,U p){return W(a)*b%p;}
U powm(U a,U n,U p){U r=1;for(;n;n>>=1,a=mul(a,a,p))if(n&1)r=mul(r,a,p);return r;}
bool prime(U p){if(p<2)return false;for(U d:{2,3,5,7,11,13,17,19,23,29,31,37})if(p%d==0)return p==d;U d=p-1,s=0;while(!(d&1)){d>>=1;++s;}for(U a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){if(a%p==0)continue;U x=powm(a%p,d,p);if(x==1||x==p-1)continue;bool ok=false;for(U j=1;j<s;++j){x=mul(x,x,p);if(x==p-1){ok=true;break;}}if(!ok)return false;}return true;}
int leg(U a,U p){U v=powm(a%p,(p-1)/2,p);if(v==0)return 0;if(v==1)return 1;if(v==p-1)return -1;throw std::runtime_error("Euler criterion");}
struct Q{U a,b;};
// X^2 = -(3/2) X - 3. p < 2^62, so sums of up to 3 residues fit U.
Q qm(Q x,Q y,U p,U h){U z=mul(x.b,y.b,p);return {(mul(x.a,y.a,p)+mul(z,p-3,p))%p,(mul(x.a,y.b,p)+mul(x.b,y.a,p)+mul(z,h,p))%p};}
Q qp(U n,U p,U h){Q r{1,0},x{0,1};for(;n;n>>=1,x=qm(x,x,p,h))if(n&1)r=qm(r,x,p,h);return r;}
int sign2(U n,U p){return leg(mul(3,(powm(2,n,p)+1)%p,p),p);}
int sign3(U n,U p){U h=p-mul(3,(p+1)/2,p);Q r=qp(n,p,h);U a=(r.a+p-1)%p,b=r.b;U norm=(mul(a,a,p)+mul(mul(a,b,p),h,p)+mul(3,mul(b,b,p),p))%p;return leg(mul(22,norm,p),p);}
struct Stats{U hits=0,misses=0,trials=0,zeros=0,maxk=0,maxtrials=0,maxks=0,maxtrialss=0;};
bool scan(U s,int m,Stats& st){U n=s*s,p=(n-1)/m;if(!(p&1))--p;U t=0;for(;p>13&&p>n/(m+1);p-=2){if(!prime(p))continue;++t;++st.trials;int v=m==2?sign2(n,p):sign3(n,p);if(v==0)++st.zeros;if(v==-1){++st.hits;U k=n-m*p;if(k>st.maxk){st.maxk=k;st.maxks=s;}if(t>st.maxtrials){st.maxtrials=t;st.maxtrialss=s;}return true;}}++st.misses;return false;}
void report(int m,Stats s){std::cout<<"band="<<m<<" hits="<<s.hits<<" misses="<<s.misses<<" prime_trials="<<s.trials<<" zero="<<s.zeros<<" max_offset="<<s.maxk<<" offset_root="<<s.maxks<<" max_trials="<<s.maxtrials<<" trials_root="<<s.maxtrialss<<'\n';}
int main(int argc,char**argv){if(argc==4&&std::string(argv[1])=="sign"){U n=std::stoull(argv[2]),p=std::stoull(argv[3]);if(p<=13||p>=(1ULL<<62)||!prime(p))return 2;std::cout<<sign2(n,p)<<" "<<sign3(n,p)<<'\n';return 0;}if(argc!=3)return 2;U lo=std::stoull(argv[1]),hi=std::stoull(argv[2]);if(lo<9||hi>2000000000ULL||lo>hi||!(lo&1)||!(hi&1))return 2;Stats a,b;U neither=0;for(U s=lo;s<=hi;s+=2){bool x=scan(s,2,a),y=scan(s,3,b);if(!x||!y)std::cout<<"miss root="<<s<<" band2="<<x<<" band3="<<y<<'\n';if(!x&&!y)++neither;}report(2,a);report(3,b);std::cout<<"neither="<<neither<<'\n';}
