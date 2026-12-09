// Independent odd-prime-only finite sieve, factorwise method from #166.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t; using P=std::vector<int>;
int p; P inv,chi;
int mod(int x){x%=p;return x<0?x+p:x;}
int pw(int a,U k){int r=1;while(k){if(k&1)r=mod(r*a);a=mod(a*a);k>>=1;}return r;}
void trim(P& a){while(!a.empty()&&!a.back())a.pop_back();}
int deg(const P&a){return int(a.size())-1;}
P rem(P a,const P& b){assert(!b.empty());for(int k=deg(a);k>=deg(b);--k){int c=mod(a[k]*inv[b.back()]);for(int j=0;j<=deg(b);++j)a[k-deg(b)+j]=mod(a[k-deg(b)+j]-c*b[j]);}trim(a);return a;}
P add(P a,const P&b){a.resize(std::max(a.size(),b.size()));for(size_t i=0;i<b.size();++i)a[i]=mod(a[i]+b[i]);trim(a);return a;}
P prod(const P&a,const P&b){if(a.empty()||b.empty())return {};P c(a.size()+b.size()-1);for(size_t i=0;i<a.size();++i)for(size_t j=0;j<b.size();++j)c[i+j]+=a[i]*b[j];for(int&v:c)v=mod(v);trim(c);return c;}
P mul(const P&a,const P&b,const P&h){return rem(prod(a,b),h);}
int res(P a,P b){int r=1;while(!b.empty()){int m=deg(a),n=deg(b);if(n==0)return mod(r*pw(b[0],m));P c=rem(a,b);if(c.empty())return 0;r=mod(r*pw(b.back(),m-deg(c))*(m*n%2?-1:1));a=b;b=c;}return 0;}
std::pair<P,P> geom(U n,const P&h){if(!n)return {{1},{}};auto [v,g]=geom(n/2,h);P z=mul(v,v,h),t=add(g,mul(v,g,h));if(n&1)return {mul(z,{0,1},h),add(t,z)};return {z,t};}
void field(int k){p=k;inv.assign(p,0);chi.assign(p,-1);chi[0]=0;for(int i=1;i<p;++i){inv[i]=pw(i,p-2);chi[mod(i*i)]=1;}}
U qpower(U n){U q=1;while(q<=n/p)q*=p;return q;}
struct Factor{P h;int e;U period=0;std::vector<int8_t> cache;};
Factor prepare(P h,int e){Factor f{h,e,0,{}};if(deg(h)==0||p>47)return f;P v={1},g;for(U k=1;k<=100000;++k){g=add(g,v);v.insert(v.begin(),0);v=rem(v,h);if(v==P{1}&&g.empty()){f.period=k;f.cache.assign(k,-2);break;}}return f;}
int character(U d,Factor&f){if(deg(f.h)==0)return 1;U k=f.period?d%f.period:d;if(f.period&&f.cache[k]!=-2)return f.cache[k];P g=geom(k,f.h).second;int c=g.empty()?0:chi[res(f.h,g)]*(deg(g)%2?chi[f.h.back()]:1);if(f.period)f.cache[k]=c;return c;}
using Raw=std::vector<std::pair<P,int>>;
struct Band{bool zero;std::vector<Factor>fs;};
Band build(int m,bool scaled,const Raw* raw){P h(m+1);h[0]=!scaled;for(int j=1;j<=m;++j)h[j]=inv[j];if(scaled)h.erase(h.begin());int sum=0;for(int a:h)sum=mod(sum+a);Band b{sum==0,{}};if(raw){P product={h.back()};for(auto [f,e]:*raw){assert(e>0&&f.back()==1&&f[0]);for(int i=0;i<e;++i)product=prod(product,f);b.fs.push_back(prepare(f,e));}assert(product==h);}else b.fs.push_back(prepare(h,1));return b;}
int test(U n,Band&b){U d=n;while(d%p==0)d/=p;if(d!=n&&b.zero)return 0;if(d==1)return 1;int c=1;for(auto&f:b.fs){int v=character(d,f);if(!v)return 0;if(f.e%2)c*=v;}return c;}
int direct(int n){U q=qpower(n);P a(n);a[0]=(q==1);for(int j=1;j<=int(n/q);++j)a[j*q%n]=mod(a[j*q%n]+inv[j]);std::vector<P>A(n-1,P(n-1));for(int i=0;i<n-1;++i)for(int j=0;j<n-1;++j)A[i][j]=mod(a[(i-j+n)%n]-a[(n-1-j+n)%n]);int z=1;for(int i=0;i<n-1;++i){int k=i;while(k<n-1&&!A[k][i])++k;if(k==n-1)return 0;if(k!=i){std::swap(A[k],A[i]);z=mod(-z);}z=mod(z*A[i][i]);for(int j=i+1;j<n-1;++j){int c=mod(A[j][i]*inv[A[i][i]]);for(int h=i+1;h<n-1;++h)A[j][h]=mod(A[j][h]-c*A[i][h]);}}return z;}
int main(int argc,char**argv){assert(argc==5);U lo=std::stoull(argv[1]),hi=std::stoull(argv[2]);int bound=std::stoi(argv[3]);assert(lo>=3&&hi<=100000001&&lo%2&&hi%2&&lo<=hi&&bound<=257);std::ifstream in(argv[4]);assert(in);std::map<std::pair<int,int>,Raw>raw;int pp,m,k;while(in>>pp>>m>>k){Raw fs;while(k--){int e,d;in>>e>>d;P f(d+1);for(auto&v:f)in>>v;fs.push_back({f,e});}raw[{pp,m}]=fs;}std::vector<uint32_t>roots;for(U s=lo;s<=hi;s+=2)roots.push_back(s);std::cout<<"all odd roots "<<roots.size()<<std::endl;int checks=0;for(int prime=3;prime<=bound;prime+=2){bool ok=true;for(int j=3;j*j<=prime;j+=2)if(prime%j==0){ok=false;break;}if(!ok)continue;field(prime);std::map<int,Band>bs;auto band=[&](int m,bool scaled)->Band&{int key=scaled?m:-m;auto it=bs.find(key);if(it==bs.end()){auto r=raw.find({p,m});it=bs.emplace(key,build(m,scaled,scaled&&r!=raw.end()?&r->second:nullptr)).first;}return it->second;};if(p<=61)for(int n=3;n<=79;n+=2){U q=qpower(n);assert(test(n,band(n/q,q>1))==chi[direct(n)]);++checks;}size_t w=0;U q=1,last=0;for(U s:roots){U n=s*s;while(q<=n/p)q*=p;if(test(n,band(n/q,q>1))==-1)last=s;else roots[w++]=s;}std::cout<<p<<" hits "<<roots.size()-w<<" remain "<<w<<" last "<<last<<std::endl;roots.resize(w);if(roots.empty())break;}std::cout<<"determinant controls "<<checks<<std::endl;for(U s:roots)std::cout<<"UNRESOLVED "<<s<<" "<<s*s<<std::endl;return !roots.empty();}
