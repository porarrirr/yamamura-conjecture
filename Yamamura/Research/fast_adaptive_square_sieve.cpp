#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using U=uint64_t; using P=std::vector<int>;
int p; std::vector<int> inv,chi;
int mod(int64_t a){a%=p;return a<0?a+p:a;}
int powm(int a,U b){int r=1;for(;b;b>>=1,a=mod(1LL*a*a))if(b&1)r=mod(1LL*r*a);return r;}
void field(int prime){p=prime;inv.assign(p,0);chi.assign(p,-1);chi[0]=0;for(int j=1;j<p;++j){inv[j]=powm(j,p-2);chi[mod(1LL*j*j)]=1;}}
void trim(P& a){while(!a.empty()&&!a.back())a.pop_back();}
int deg(const P& a){return int(a.size())-1;}
P rem(P a,const P& b){int iv=inv[b.back()];for(int k=deg(a);k>=deg(b);--k){int c=mod(1LL*a[k]*iv);if(c)for(int j=0;j<=deg(b);++j)a[k-deg(b)+j]=mod(a[k-deg(b)+j]-1LL*c*b[j]);}trim(a);return a;}
P add(P a,const P& b){a.resize(std::max(a.size(),b.size()));for(size_t j=0;j<b.size();++j)a[j]=mod(a[j]+b[j]);trim(a);return a;}
P mul(const P& a,const P& b,const P& h){if(a.empty()||b.empty())return {};P c(a.size()+b.size()-1);for(size_t i=0;i<a.size();++i)for(size_t j=0;j<b.size();++j)c[i+j]=mod(c[i+j]+1LL*a[i]*b[j]);return rem(c,h);}
int res(P a,P b){int u=1;while(!b.empty()){int m=deg(a),n=deg(b);if(n==0)return mod(1LL*u*powm(b[0],m));P c=rem(a,b);if(c.empty())return 0;u=mod(1LL*u*powm(b.back(),m-deg(c))*(m*n%2?-1:1));a=b;b=c;}return 0;}
std::pair<P,P> geom(U d,const P& h){if(!d)return {rem({1},h),{}};auto [v,g]=geom(d/2,h);P v2=mul(v,v,h),g2=add(g,mul(v,g,h));if(d&1)return {mul(v2,{0,1},h),add(g2,v2)};return {v2,g2};}
U qpower(U n){U q=1;while(q<=n/p)q*=p;return q;}
struct Band {P h;int h1=0;U period=0;std::vector<int8_t> cache;};
Band make_band(int m,bool scaled){Band b; b.h.resize(m+1);b.h[0]=!scaled;b.h1=b.h[0];for(int j=1;j<=m;++j){b.h[j]=inv[j];b.h1=mod(b.h1+inv[j]);}if(scaled)b.h.erase(b.h.begin());return b;}
// A return (X^L,G_L)=(1,0) in F_p[X]/h proves geometric periodicity.
void init_cache(Band& b,U cap){if(deg(b.h)<=0)return;P v={1},g={};for(U k=1;k<=cap;++k){g=add(g,v);v.insert(v.begin(),0);v=rem(v,b.h);if(v==P{1}&&g.empty()){b.period=k;b.cache.assign(k,-2);return;}}}
int exact_residue(U n,const Band& b){U d=n;while(d%p==0)d/=p;if(d!=n&&!b.h1)return 0;if(d==1)return 1;if(deg(b.h)==0)return powm(b.h[0],d-1);P g=geom(d,b.h).second;if(g.empty())return 0;return mod(1LL*powm(b.h.back(),d-1-deg(g))*res(b.h,g));}
int squareclass(U n,Band& b){U d=n;while(d%p==0)d/=p;if(d!=n&&!b.h1)return 0;if(d==1||deg(b.h)==0)return 1;U k=b.period?d%b.period:d;if(b.period&&b.cache[k]!=-2)return b.cache[k];P g=geom(k,b.h).second;int c=0;if(!g.empty()){c=chi[res(b.h,g)];if(deg(g)%2)c*=chi[b.h.back()];}if(b.period)b.cache[k]=c;return c;}
int direct(int n){int q=qpower(n);P col(n);col[0]=(q==1);for(int j=1;j<=n/q;++j)col[j*q%n]=mod(col[j*q%n]+inv[j]);std::vector<P> A(n-1,P(n-1));for(int i=0;i<n-1;++i)for(int j=0;j<n-1;++j)A[i][j]=mod(col[(i-j+n)%n]-col[(n-1-j+n)%n]);int z=1;for(int i=0;i<n-1;++i){int k=i;while(k<n-1&&!A[k][i])++k;if(k==n-1)return 0;if(k!=i){std::swap(A[k],A[i]);z=mod(-z);}z=mod(1LL*z*A[i][i]);int iv=inv[A[i][i]];for(int j=i+1;j<n-1;++j){int c=mod(1LL*A[j][i]*iv);for(int h=i+1;h<n-1;++h)A[j][h]=mod(A[j][h]-1LL*c*A[i][h]);}}return z;}
bool dyadic(U n){U q=U(1)<<(63-__builtin_clzll(n));return n>=9&&!(n>=q+q/2&&n<q+3*q/4);}
std::vector<int> primes(int bound){std::vector<int> ps;for(int k=3;k<=bound;k+=2){bool prime=true;for(int j=3;j*j<=k;j+=2)if(k%j==0){prime=false;break;}if(prime)ps.push_back(k);}return ps;}
int main(int argc,char** argv){U limit=argc>1?std::stoull(argv[1]):1000001;int bound=argc>2?std::stoi(argv[2]):257;bool all=argc>3&&std::string(argv[3])=="all";if(limit<3||limit>100000001||bound<7||bound>1000)throw std::runtime_error("bounds");auto ps=primes(bound);int checks=0,zeros=0,cachechecks=0;for(int prime:ps){if(prime>61)break;field(prime);for(int n=3;n<=79;n+=2){U q=qpower(n);auto b=make_band(n/q,q>1);init_cache(b,100);int a=exact_residue(n,b),d=direct(n);if(a!=d||squareclass(n,b)!=chi[d])throw std::runtime_error("direct mismatch");++checks;zeros+=d==0;cachechecks+=b.period!=0;}}std::cout<<"direct checks "<<checks<<", zero controls "<<zeros<<", cache controls "<<cachechecks<<std::endl;
std::vector<uint32_t> roots;U total=0,dyadic_count=0;for(U s=3;s<=limit;s+=2){++total;if(dyadic(s*s)){++dyadic_count;if(!all)continue;}roots.push_back(s);}U initial=roots.size();std::cout<<"roots "<<total<<", dyadic "<<dyadic_count<<", odd-prime search "<<initial<<std::endl;
for(int prime:ps){if(roots.empty())break;field(prime);std::vector<Band> bands(p),small(p);for(int m=1;m<p;++m){bands[m]=make_band(m,true);small[m]=make_band(m,false);if(p<=31)init_cache(bands[m],20000);}U count=0,last=0,hardcount=0,cachehits=0;size_t write=0;U q=1;for(U s:roots){U n=s*s;while(q<=n/p)q*=p;auto& b=(q==1?small[n]:bands[n/q]);cachehits+=b.period!=0;int c=squareclass(n,b);if(c==-1){++count;last=s;hardcount+=!dyadic(n);}else roots[write++]=s;}roots.resize(write);std::cout<<p<<" witness "<<count<<" hard "<<hardcount<<" last "<<last<<" remaining "<<roots.size()<<" periodic "<<cachehits<<std::endl;if(roots.size()<20){for(U s:roots)std::cout<<"SURVIVOR "<<s<<" "<<s*s<<std::endl;}}
std::cout<<"FINAL root_limit "<<limit<<" prime_bound "<<bound<<" odd_witness "<<initial-roots.size()<<" remaining "<<roots.size()<<std::endl;for(U s:roots)std::cout<<"UNRESOLVED "<<s<<" "<<s*s<<std::endl;return roots.empty()?0:1;}
