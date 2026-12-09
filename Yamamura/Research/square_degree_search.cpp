#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using U=uint64_t; using P=std::vector<int>;
int p;
int mod(int64_t a){a%=p;return a<0?a+p:a;}
int powm(int a,U b){int r=1;for(;b;b>>=1,a=mod(1LL*a*a))if(b&1)r=mod(1LL*r*a);return r;}
void trim(P& a){while(!a.empty()&&!a.back())a.pop_back();}
int deg(const P& a){return int(a.size())-1;}
P rem(P a,const P& b){int iv=powm(b.back(),p-2);for(int k=deg(a);k>=deg(b);--k){int c=mod(1LL*a[k]*iv);if(c)for(int j=0;j<=deg(b);++j)a[k-deg(b)+j]=mod(a[k-deg(b)+j]-1LL*c*b[j]);}trim(a);return a;}
P add(P a,const P& b){a.resize(std::max(a.size(),b.size()));for(size_t j=0;j<b.size();++j)a[j]=mod(a[j]+b[j]);trim(a);return a;}
P mul(const P& a,const P& b,const P& h){if(a.empty()||b.empty())return {};P c(a.size()+b.size()-1);for(size_t i=0;i<a.size();++i)for(size_t j=0;j<b.size();++j)c[i+j]=mod(c[i+j]+1LL*a[i]*b[j]);return rem(c,h);}
int res(P a,P b){int u=1;while(!b.empty()){int m=deg(a),n=deg(b);if(n==0)return mod(1LL*u*powm(b[0],m));P c=rem(a,b);if(c.empty())return 0;u=mod(1LL*u*powm(b.back(),m-deg(c))*(m*n%2?-1:1));a=b;b=c;}return 0;}
// (X^d,1+...+X^(d-1)) in F_p[X]/(h).
std::pair<P,P> geom(U d,const P& h){if(!d)return {rem({1},h),{}};auto [v,g]=geom(d/2,h);P v2=mul(v,v,h),g2=add(g,mul(v,g,h));if(d&1)return {mul(v2,{0,1},h),add(g2,v2)};return {v2,g2};}
U qpower(U n){U q=1;while(q<=n/p)q*=p;return q;}
// Returns Res(G_n, p^e F_n) mod p for odd n. Remove the monomial X when q>1.
int residue(U n){U q=qpower(n),d=n;while(d%p==0)d/=p;int m=n/q;P H(m+1);H[0]=(q==1);int h1=H[0];for(int j=1;j<=m;++j){H[j]=powm(j,p-2);h1=mod(h1+H[j]);}if(d!=n&&!h1)return 0;if(q>1)H.erase(H.begin());if(d==1)return 1;if(deg(H)==0)return powm(H[0],d-1);P g=geom(d,H).second;if(g.empty())return 0;return mod(1LL*powm(H.back(),d-1-deg(g))*res(H,g));}
// Independent direct quotient matrix, valid also when p|n.
int direct(int n){int q=qpower(n);P col(n);col[0]=(q==1);for(int j=1;j<=n/q;++j)col[j*q%n]=mod(col[j*q%n]+powm(j,p-2));std::vector<P> A(n-1,P(n-1));for(int i=0;i<n-1;++i)for(int j=0;j<n-1;++j)A[i][j]=mod(col[(i-j+n)%n]-col[(n-1-j+n)%n]);int z=1;for(int i=0;i<n-1;++i){int k=i;while(k<n-1&&!A[k][i])++k;if(k==n-1)return 0;if(k!=i){std::swap(A[k],A[i]);z=mod(-z);}z=mod(1LL*z*A[i][i]);int iv=powm(A[i][i],p-2);for(int j=i+1;j<n-1;++j){int c=mod(1LL*A[j][i]*iv);for(int h=i+1;h<n-1;++h)A[j][h]=mod(A[j][h]-1LL*c*A[i][h]);}}return z;}
bool dyadic(U n){U q=1;while(q<=n/2)q*=2;return n>=9 && !(n>=q+q/2&&n<q+3*q/4);}
int main(int argc,char** argv){U limit=argc>1?std::stoull(argv[1]):100001;int bound=argc>2?std::stoi(argv[2]):257;if(limit<3||limit>10000001||bound<3||bound>1000)throw std::runtime_error("bounds");std::vector<int> primes;for(int k=3;k<=bound;k+=2){bool prime=true;for(int j=3;j*j<=k;j+=2)if(k%j==0){prime=false;break;}if(prime)primes.push_back(k);}if(argc>3){U n=limit*limit;for(int k:primes){p=k;int r=residue(n);std::cout<<p<<" "<<r<<" "<<(r?powm(r,(p-1)/2):0)<<"\n";}return 0;}int checks=0,zero=0;for(int n=3;n<=59;n+=2)for(int k:primes){if(k>61)break;p=k;int a=residue(n),b=direct(n);if(a!=b)throw std::runtime_error("direct mismatch");++checks;zero+=a==0;}std::cerr<<"direct checks "<<checks<<", zero controls "<<zero<<"\n";U missing=0,dyadic_only=0,odd=0,hard=0,hard_missing=0;std::map<int,U> hist;int record=0,hard_record=0;for(U s=3;s<=limit;s+=2){U n=s*s;int witness=0;for(int k:primes){p=k;int r=residue(n);if(r&&powm(r,(p-1)/2)==p-1){witness=p;break;}}if(witness){++odd;++hist[witness];if(witness>record || (!dyadic(n)&&witness>hard_record)){record=std::max(record,witness);if(!dyadic(n))hard_record=witness;std::cout<<"RECORD "<<s<<" "<<n<<" "<<witness<<" dyadic "<<dyadic(n)<<" singular";for(int k:primes){if(k>=witness)break;p=k;if(!residue(n))std::cout<<" "<<k;}std::cout<<"\n";}}else{++missing;if(dyadic(n))++dyadic_only;else{++hard_missing;std::cout<<"UNRESOLVED "<<s<<" "<<n<<"\n";}}if(!dyadic(n))++hard;}
std::cout<<"root_limit "<<limit<<" prime_bound "<<bound<<" odd_witness "<<odd<<" odd_missing "<<missing<<" dyadic_only "<<dyadic_only<<" hard "<<hard<<" hard_missing "<<hard_missing<<"\n";for(auto [k,c]:hist)std::cout<<k<<" "<<c<<"\n";}
