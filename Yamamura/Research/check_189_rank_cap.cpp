
// Exact GMP replay of the cubic internal collision cap. No prime factorization.
// Compile: g++ -O3 -std=c++17 -pthread check_189_rank_cap.cpp -lgmpxx -lgmp -o /tmp/check-189-cap
#include <gmpxx.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>
using Z=mpz_class; using P=std::vector<Z>;
static auto start=std::chrono::steady_clock::now();
static void ck(bool b,const char*msg){ if(!b)throw std::runtime_error(msg); }
static size_t bits(const Z&a){return a==0?0:mpz_sizeinbase(a.get_mpz_t(),2);}
static size_t bits(const P&a){size_t b=0; for (const auto &x:a)b=std::max(b,bits(x));return b;}
static void note(const char*s,size_t b=0){
 std::cout<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()
 <<" "<<s<<" "<<b<<std::endl;
}
static Z gcd(const Z&a,const Z&b){Z g;mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return g;}
static Z product(P a){while(a.size()>1){for(size_t j=0;j<a.size()/2;j++)a[j]=a[2*j]*a[2*j+1];if(a.size()%2)a[a.size()/2]=a.back();a.resize((a.size()+1)/2);}return a.empty()?Z(1):std::move(a[0]);}
static Z denominator(unsigned n){
 std::vector<uint8_t> s(n+1,1);s[0]=s[1]=0;
 for(unsigned p=2;p<=n/p;p++)if(s[p])for(unsigned k=p*p;k<=n;k+=p)s[k]=0;
 P a;for(unsigned p=2;p<=n;p++)if(s[p]){
  unsigned q=p;while(q<=n/p)q*=p;a.emplace_back(q);
 }return product(std::move(a));
}
static mpq_class harmon(unsigned r,unsigned l,unsigned h){
 if(l>=h)return 0;
 if(h-l<=16){mpq_class a=0;for(unsigned j=l;j<h;j++)a+=mpq_class(1,r+189*j);return a;}
 const unsigned m=l+(h-l)/2;return harmon(r,l,m)+harmon(r,m,h);
}
static P cleared(unsigned n,const Z&D,unsigned workers){
 P a(189);std::atomic<unsigned> next{1};std::vector<std::thread> ts;
 for(unsigned i=0;i<workers;i++)ts.emplace_back([&]{
  for(unsigned r;(r=next.fetch_add(1))<=189;){
   const auto s=harmon(r,0,(n-r)/189+1);
   ck(mpz_divisible_p(D.get_mpz_t(),s.get_den_mpz_t()),"denominator");
   Z q;mpz_divexact(q.get_mpz_t(),D.get_mpz_t(),s.get_den_mpz_t());
   a[r%189]=q*s.get_num();
  }
 });
 for(auto &t:ts)t.join();
 a[0]+=D;return a;
}
static void trim(P&a){while(!a.empty()&&a.back()==0)a.pop_back();}
static P polyAdd(P a,const P&b,int scale=1,size_t shift=0){
 a.resize(std::max(a.size(),b.size()+shift));
 for(size_t i=0;i<b.size();i++)a[i+shift]+=scale*b[i];
 trim(a);return a;
}
static P red(P a,const std::vector<std::pair<size_t,int>>&tail,size_t d){
 while(a.size()>d){
  const size_t k=a.size()-1-d;
  for(auto [i,c]:tail)a[i+k]-=c*a.back();
  a.pop_back();
 }trim(a);return a;
}
static const std::vector<std::pair<size_t,int>> phi={{0,1},{3,-1},{9,1},{12,-1},{18,1},{24,-1},{27,1},{33,-1}};
static const std::vector<std::pair<size_t,int>> cubic={{0,-28},{1,-21}};
static P conv(const P&a,const P&b){
 if(a.empty()||b.empty())return {};
 P v(a.size()+b.size()-1);
 if(std::min(a.size(),b.size())<=3){
  for(size_t i=0;i<a.size();i++)for(size_t j=0;j<b.size();j++)
   mpz_addmul(v[i+j].get_mpz_t(),a[i].get_mpz_t(),b[j].get_mpz_t());
  return v;
 }
 const size_t w=bits(a)+bits(b)+8;
 // At most 160 million bits per packed polynomial, apart from a single coefficient.
 const size_t B=std::max<size_t>(1,std::min(std::max(a.size(),b.size()),160000000/w));
 auto chunks=[&](const P &a){P c;
  for(size_t j=0;j<a.size();j+=B){Z z;for(size_t i=std::min(j+B,a.size());i>j;--i){z<<=w;z+=a[i-1];}c.push_back(std::move(z));}
  return c;
 };
 const P A=chunks(a),B1=&a==&b?P{}:chunks(b);const P&C=&a==&b?A:B1;
 const Z base=Z(1)<<w;
 for(size_t i=0;i<A.size();i++)for(size_t j=&a==&b?i:0;j<C.size();j++){
  Z z=A[i]*C[j],r;
  const size_t len=std::min(B,a.size()-i*B)+std::min(B,b.size()-j*B)-1;
  for(size_t k=0;k<len;k++){
   mpz_fdiv_r_2exp(r.get_mpz_t(),z.get_mpz_t(),w);
   mpz_fdiv_q_2exp(z.get_mpz_t(),z.get_mpz_t(),w);
   if(mpz_tstbit(r.get_mpz_t(),w-1)){r-=base;z+=1;}
   v[(i+j)*B+k]+=(&a==&b&&i!=j)?2*r:r;
  }ck(z==0,"signed unpack");
 }return v;
}
static P k63(const P&a){return red(a,phi,36);}

static P kmul(const P&a,const P&b){
 if(a.empty()||b.empty())return {};
 if(bits(a)+bits(b)<1000000)return red(conv(a,b),phi,36);
 const size_t d=36,w=bits(a)+bits(b)+8;
 static const auto reductions=[](){
   std::vector<std::vector<std::pair<size_t,int>>> L(71);
   for(size_t j=0;j<71;j++){
    P t(j+1);t[j]=1;t=red(std::move(t),phi,36);
    for(size_t i=0;i<t.size();i++)if(t[i]!=0)L[j].emplace_back(i,t[i].get_si());
   }
   return L;
 }();
 // Pack lazily and reduce each digit immediately; do not materialize a
 // 71-term convolution, or both complete packed inputs, at the large degree.
 const size_t B=std::max<size_t>(1,std::min(std::max(a.size(),b.size()),1400000000/w));
 auto pack=[&](const P &v,size_t start){Z z;
  for(size_t i=std::min(start+B,v.size());i>start;--i){z<<=w;z+=v[i-1];}
  return z;
 };
 P out(d);const Z base=Z(1)<<w;
 for(size_t i=0;i<a.size();i+=B){
  const Z A=pack(a,i);
  for(size_t j=&a==&b?i:0;j<b.size();j+=B){
   const bool off=&a==&b&&i!=j;
   Z z=(&a==&b&&i==j)?Z(A*A):Z(A*pack(b,j)),r;
   const size_t len=std::min(B,a.size()-i)+std::min(B,b.size()-j)-1;
   for(size_t k=0;k<len;k++){
    mpz_fdiv_r_2exp(r.get_mpz_t(),z.get_mpz_t(),w);
    mpz_fdiv_q_2exp(z.get_mpz_t(),z.get_mpz_t(),w);
    if(mpz_tstbit(r.get_mpz_t(),w-1)){r-=base;z+=1;}
    for(auto [idx,s]:reductions[i+j+k]){
     const long c=s*(off?2:1);
     if(c>0)mpz_addmul_ui(out[idx].get_mpz_t(),r.get_mpz_t(),c);
     else mpz_submul_ui(out[idx].get_mpz_t(),r.get_mpz_t(),-c);
    }
   }ck(z==0,"signed unpack (reduced)");
  }
 }
 trim(out);return out;
}
static P emul(const P&a,const P&b){return red(conv(a,b),cubic,3);}
static P kconj(const P&a,unsigned g){
 P b(63);for(size_t i=0;i<a.size();i++)b[i*g%63]+=a[i];return red(std::move(b),phi,36);
}
static P shift(P a,size_t t){a.insert(a.begin(),t,0);return a;}
static P to63(P A){
 P a,b,c;
 for(size_t i=0;i<A.size();i+=3){a.push_back(std::move(A[i]));b.push_back(std::move(A[i+1]));c.push_back(std::move(A[i+2]));}
 a=red(std::move(a),phi,36);b=red(std::move(b),phi,36);c=red(std::move(c),phi,36);
 auto cube=[](const P&a){return kmul(kmul(a,a),a);};
 P W=polyAdd(cube(a),cube(b),1,1);W=polyAdd(std::move(W),cube(c),1,2);
 W=polyAdd(std::move(W),kmul(kmul(a,b),c),-3,1);
 return red(std::move(W),phi,36);
}
static P in_real_cubic(P A){
 P W=to63(std::move(A));note("K63 bits",bits(W));
 W=kmul(W,kconj(W,8));note("after 8 bits",bits(W));
 W=kmul(W,kconj(W,55));note("after 55 bits",bits(W));W.resize(36);
 // E(t) basis eta^i t^j, index i+3j. Reconstruct all 36 rows to check extraction.
 int I[9]={0,1,2,3,4,5,7,9,28};
 int C[9][9]={{18,14,-82,34,26,-96,0,50,36},{0,-1,-1,10,11,-6,0,8,0},{0,-1,5,-2,-1,6,0,-4,0},{0,-8,28,-28,22,36,18,-14,-18},{0,1,4,-4,4,9,0,1,0},{0,1,-2,2,-2,-3,0,1,0},{0,14,20,-14,8,48,0,-28,-18},{0,5,-1,-5,-1,3,0,-4,0},{0,-1,-1,1,-1,-3,0,2,0}};
 P coef(9);for(size_t i=0;i<9;i++)for(size_t j=0;j<9;j++)if(C[i][j])coef[i]+=C[i][j]*W[I[j]];
 P eta(63),t(63);
 for(int i:{1,2,4,8,16,31,32,47,55,59,61,62})eta[i]=1;
 t[7]=t[56]=1;eta=k63(eta);t=k63(t);
 const P etas[3]={{1},eta,kmul(eta,eta)},ts[3]={{1},t,kmul(t,t)};
 P got(36);
 for(unsigned j=0;j<3;j++)for(unsigned i=0;i<3;i++){
  const P Q=kmul(etas[i],ts[j]);
  for(size_t k=0;k<Q.size();k++) if(Q[k]!=0)got[k]+=Q[k]*coef[i+3*j];
 }
 for(size_t i=0;i<36;i++)ck(got[i]==18*W[i],"E(t) projection");
 P{}.swap(W);P{}.swap(got);note("E(t) bits",bits(coef));
 const P a(coef.begin(),coef.begin()+3),b(coef.begin()+3,coef.begin()+6),c(coef.begin()+6,coef.end());
 const P d=polyAdd(a,c,3),u=polyAdd(polyAdd({},b,3),c,-1);
 P v=emul(a,polyAdd(emul(d,d),emul(b,u),-1));
 v=polyAdd(std::move(v),emul(c,polyAdd(emul(b,d),emul(c,u),-1)));
 v=polyAdd(std::move(v),emul(b,polyAdd(emul(b,b),emul(c,d),-1)),-1);
 v.resize(3);return v;
}
static Z strip(Z x,const Z&D){x=abs(x);while(x>1){const Z g=gcd(x,D);if(g==1)break;mpz_divexact(x.get_mpz_t(),x.get_mpz_t(),g.get_mpz_t());}return x;}

static Z cap(const P&v,const Z&D){
 const Z &a=v[0],&b=v[1],&c=v[2];
 const Z B=28*c*c-a*b,C=b*b-c*(a+21*c);
 note("quadratic B bits",bits(B));note("quadratic C bits",bits(C));
 Z h=gcd(B,C);note("raw two-quadratic gcd bits",bits(h));
 if(h==0){
  ck(b==0&&c==0&&a!=0,"both rank quadratics zero");
  Z g=strip(a,D);
  if(g==1)std::cout<<"pair Jacobi 1 (constant)"<<std::endl;
  else std::cout<<"pair Jacobi not applied (rough content)"<<std::endl;
  return g;
 }
 h=strip(std::move(h),D);note("rough two-quadratic gcd bits",bits(h));
 if(h==1){std::cout<<"pair Jacobi 1"<<std::endl;return h;}
 const Z x=a%h,y=b%h,z=c%h;
 if(gcd(h,gcd(x,z))==1){
  const Z H=strip(h,z);
  if(H==1)std::cout<<"pair Jacobi 1"<<std::endl;
  else{
   const Z b0=y%H,c0=z%H,s=-2*c0*(b0+3*c0);
   ck(gcd(s,H)==1,"Jacobi unit");
   std::cout<<"pair Jacobi "<<mpz_jacobi(s.get_mpz_t(),H.get_mpz_t())<<std::endl;
  }
 }else std::cout<<"pair Jacobi not applied (rough content)"<<std::endl;
 const Z A=(x+21*z)*(x+21*z)-y*(21*y+28*z);
 return gcd(h,A);
}
int main(int argc,char**argv){
 const unsigned n=argc>1?std::stoul(argv[1]):1701;
 ck(n>=189&&n%189==0&&n<=234365481,"replay degree range");
 const unsigned threads=argc>2?std::stoul(argv[2]):4;
 ck(threads&&threads<=16,"worker bound");
 const Z D=denominator(n);note("D bits",bits(D));
 P A=cleared(n,D,threads);note("A bits",bits(A));A=in_real_cubic(std::move(A));note("E bits",bits(A));

 if(argc>3){
  FILE*f=fopen(argv[3],"wb");ck(f!=nullptr,"output open");
  for(const auto&x:A)ck(mpz_out_raw(f,x.get_mpz_t())>0,"write coordinate");
  ck(!fclose(f),"output close");note("saved GMP raw a,b,c scaled by 18^3");
 }

 const Z h=cap(A,D);note("rough cap bits",bits(h));
 if(bits(h)<1024)std::cout<<"rough cap "<<h<<std::endl;
 if(n==189||n==1701||n==1750329)ck(h==1,"reference cap not 1");
}
