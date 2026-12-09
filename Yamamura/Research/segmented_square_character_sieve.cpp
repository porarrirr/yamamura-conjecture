#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using U=uint64_t; using P=std::vector<int>;
int p; std::vector<int> iv,chi;
int mod(int a){a%=p;return a<0?a+p:a;}
int powm(int a,U b){int r=1;for(;b;b>>=1,a=mod(a*a))if(b&1)r=mod(r*a);return r;}
void field(int prime){p=prime;iv.assign(p,0);chi.assign(p,-1);chi[0]=0;for(int i=1;i<p;i++){iv[i]=powm(i,p-2);chi[mod(i*i)]=1;}}
void trim(P& a){while(!a.empty()&&!a.back())a.pop_back();}
int deg(const P& a){return int(a.size())-1;}
P rem(P a,const P& b){for(int k=deg(a);k>=deg(b);--k){int c=mod(a[k]*iv[b.back()]);if(c)for(int j=0;j<=deg(b);++j)a[k-deg(b)+j]=mod(a[k-deg(b)+j]-c*b[j]);}trim(a);return a;}
P add(P a,const P& b){a.resize(std::max(a.size(),b.size()));for(size_t j=0;j<b.size();j++)a[j]=mod(a[j]+b[j]);trim(a);return a;}
P prod(const P& a,const P& b){if(a.empty()||b.empty())return {};P c(a.size()+b.size()-1);for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)c[i+j]+=a[i]*b[j];for(int& v:c)v=mod(v);trim(c);return c;}
P mul(const P& a,const P& b,const P& h){return rem(prod(a,b),h);}
int res(P a,P b){int u=1;while(!b.empty()){int m=deg(a),n=deg(b);if(n==0)return mod(u*powm(b[0],m));P c=rem(a,b);if(c.empty())return 0;u=mod(u*powm(b.back(),m-deg(c))*(m*n%2?-1:1));a=b;b=c;}return 0;}
std::pair<P,P> geom(U d,const P& h){if(!d)return {{1},{}};auto [v,g]=geom(d/2,h);P v2=mul(v,v,h),g2=add(g,mul(v,g,h));if(d&1)return {mul(v2,{0,1},h),add(g2,v2)};return {v2,g2};}
P harmonic(int m,bool scaled){P h(m+1);h[0]=!scaled;for(int j=1;j<=m;j++)h[j]=iv[j];if(scaled)h.erase(h.begin());return h;}
U qpower(U n){U q=1;while(q<=n/p)q*=p;return q;}
struct Factor{P h;int mult;U period=0;std::vector<int8_t> table;};
Factor prepare(P h,int mult){Factor f{h,mult,0,{}};if(deg(h)==0)return f;P v={1},g={};if(p<=47){for(U k=1;k<=100000;k++){g=add(g,v);v.insert(v.begin(),0);v=rem(v,h);if(v==P{1}&&g.empty()){f.period=k;f.table.assign(k,-2);break;}}}return f;}
int character(U d,Factor& f){if(deg(f.h)==0)return 1;U k=f.period?d%f.period:d;if(f.period&&f.table[k]!=-2)return f.table[k];P g=geom(k,f.h).second;int c=g.empty()?0:chi[res(f.h,g)]*(deg(g)%2?chi[f.h.back()]:1);if(f.period)f.table[k]=c;return c;}
using Raw=std::vector<std::pair<P,int>>;
std::map<std::pair<int,int>,Raw> read(std::istream& in){std::map<std::pair<int,int>,Raw> all;int prime,m,k;while(in>>prime>>m>>k){Raw fs;while(k--){int e,d;in>>e>>d;P f(d+1);for(auto& v:f)in>>v;fs.push_back({f,e});}all[{prime,m}]=fs;}return all;}
struct Band{bool zeroAtOne;std::vector<Factor> fs;};
Band build(int m,bool scaled,const Raw* raw){P h=harmonic(m,scaled);int sum=0;for(int a:h)sum=mod(sum+a);Band b{sum==0,{}};if(raw){P product={h.back()};for(auto [f,e]:*raw){assert(e>0&&f.back()==1&&f[0]!=0);for(int i=0;i<e;i++)product=prod(product,f);b.fs.push_back(prepare(f,e));}if(product!=h)throw std::runtime_error("factor product mismatch");}else b.fs.push_back(prepare(h,1));return b;}
int test(U n,Band& b){U d=n;while(d%p==0)d/=p;if(d!=n&&b.zeroAtOne)return 0;if(d==1)return 1;int c=1;for(auto& f:b.fs){int v=character(d,f);if(!v)return 0;if(f.mult%2)c*=v;}return c;}
int direct(int n){U q=qpower(n);P a(n);a[0]=(q==1);for(int j=1;j<=n/q;j++)a[j*q%n]=mod(a[j*q%n]+iv[j]);std::vector<P>A(n-1,P(n-1));for(int i=0;i<n-1;i++)for(int j=0;j<n-1;j++)A[i][j]=mod(a[(i-j+n)%n]-a[(n-1-j+n)%n]);int z=1;for(int i=0;i<n-1;i++){int k=i;while(k<n-1&&!A[k][i])k++;if(k==n-1)return 0;if(k!=i){std::swap(A[k],A[i]);z=mod(-z);}z=mod(z*A[i][i]);int inv=iv[A[i][i]];for(int j=i+1;j<n-1;j++){int c=mod(A[j][i]*inv);for(int h=i+1;h<n-1;h++)A[j][h]=mod(A[j][h]-c*A[i][h]);}}return z;}
std::vector<int> primes(int bound){std::vector<int> ps;for(int k=3;k<=bound;k+=2){bool ok=true;for(int j=3;j*j<=k;j+=2)if(k%j==0){ok=false;break;}if(ok)ps.push_back(k);}return ps;}
bool hard(U n){U q=U(1)<<(63-__builtin_clzll(n));return n>=q+q/2&&n<q+3*q/4;}
int main(int argc,char**argv){if(argc!=5)return 2;U lo=std::stoull(argv[1]),hi=std::stoull(argv[2]);int bound=std::stoi(argv[3]);assert(lo>=3&&hi<=100000001&&lo%2&&hi%2&&lo<=hi&&bound<=257);std::ifstream input(argv[4]);if(!input)throw std::runtime_error("no factors");auto raw=read(input);auto ps=primes(bound);std::vector<uint32_t> roots;U total=0;for(U s=lo;s<=hi;s+=2){total++;if(hard(s*s))roots.push_back(s);}std::cout<<"total "<<total<<" hard "<<roots.size()<<std::endl;for(int prime:ps){field(prime);std::map<int,Band> bs;auto band=[&](int m,bool scaled)->Band&{int k=scaled?m:-m;auto it=bs.find(k);if(it==bs.end()){auto r=raw.find({p,m});it=bs.emplace(k,build(m,scaled,scaled&&r!=raw.end()?&r->second:nullptr)).first;}return it->second;};if(p<=61){int checks=0;for(int n=3;n<=79;n+=2){U q=qpower(n);auto& b=band(n/q,q>1);assert(test(n,b)==chi[direct(n)]);checks++;}std::cout<<"direct "<<p<<" "<<checks<<std::endl;}size_t w=0;U q=1,last=0;for(U s:roots){U n=s*s;while(q<=n/p)q*=p;if(test(n,band(n/q,q>1))==-1)last=s;else roots[w++]=s;}std::cout<<p<<" hits "<<roots.size()-w<<" remain "<<w<<" last "<<last<<std::endl;roots.resize(w);if(roots.empty())break;}for(U s:roots)std::cout<<"UNRESOLVED "<<s<<" "<<s*s<<std::endl;return !roots.empty();}
