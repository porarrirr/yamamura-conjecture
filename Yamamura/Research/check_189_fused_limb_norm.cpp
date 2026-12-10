
// Resumable limb-aligned GMP replay, independently reusing #520's cubic cap.
// Compile: g++ -O3 -std=c++17 -pthread check_189_fused_limb_norm.cpp -lgmpxx -lgmp -o /tmp/check-189-fused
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
static const Z* poolMod=nullptr;
static void ambient(P&v){if(poolMod)for(auto&x:v)
 if(mpz_cmpabs(x.get_mpz_t(),poolMod->get_mpz_t())>=0)mpz_tdiv_r(x.get_mpz_t(),x.get_mpz_t(),poolMod->get_mpz_t());}
static bool ambientEqual(const Z&a,const Z&b){if(!poolMod)return a==b;Z d=a-b;return mpz_divisible_p(d.get_mpz_t(),poolMod->get_mpz_t());}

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
 ambient(a);trim(a);return a;
}
static P red(P a,const std::vector<std::pair<size_t,int>>&tail,size_t d){
 while(a.size()>d){
  const size_t k=a.size()-1-d;
  for(auto [i,c]:tail)a[i+k]-=c*a.back();
  a.pop_back();
 }ambient(a);trim(a);return a;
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


struct Pack { Z z; size_t len; };
static Pack packLimbs(const P&v,size_t start,size_t B,size_t w){
 ck(w%GMP_NUMB_BITS==0&&GMP_NAIL_BITS==0,"aligned GMP limbs");
 size_t len=std::min(B,v.size()-start);
 size_t high=len;
 while(high&&v[start+high-1]==0)--high;
 if(!high)return {0,len};
 const int sign=v[start+high-1]<0?-1:1;
 const size_t words=w/GMP_NUMB_BITS;
 std::vector<mp_limb_t> a(high*words);
 int carry=0;
 for(size_t i=0;i<high;i++){
  Z x=sign*v[start+i]+carry;carry=x<0?-1:0;
  if(carry)mpz_fdiv_r_2exp(x.get_mpz_t(),x.get_mpz_t(),w);
  ck(bits(x)<=w,"packed digit width");
  size_t count=0;
  mpz_export(a.data()+i*words,&count,-1,sizeof(mp_limb_t),0,0,x.get_mpz_t());
 }
 ck(carry==0,"packed top sign");
 Z z;mpz_import(z.get_mpz_t(),a.size(),-1,sizeof(mp_limb_t),0,0,a.data());
 if(sign<0)z=-z;
 return {std::move(z),len};
}
static const auto& k63Reductions(){
 static const auto L=[](){
  std::vector<std::vector<std::pair<size_t,int>>> t(106);
  for(size_t j=0;j<t.size();j++){
   P x(j+1);x[j]=1;x=red(std::move(x),phi,36);
   for(size_t i=0;i<x.size();i++)if(x[i]!=0)t[j].emplace_back(i,x[i].get_si());
  }return t;
 }();
 return L;
}
static void addPacked(P&out,const Z&z,size_t offset,size_t len,size_t w,long factor,const Z&base,const std::vector<std::vector<std::pair<size_t,int>>>&table=k63Reductions()){
 if(z==0)return;
 const auto zp=mpz_limbs_read(z.get_mpz_t());
 const size_t nz=mpz_size(z.get_mpz_t()),words=w/GMP_NUMB_BITS;
 if(z<0)factor=-factor;
 int carry=0;Z x;
 for(size_t j=0;j<len;j++){
  const size_t i=j*words;
  if(i<nz)mpz_import(x.get_mpz_t(),std::min(nz-i,words),-1,sizeof(mp_limb_t),0,0,zp+i);
  else x=0;
  if(carry)x+=1;
  carry=mpz_tstbit(x.get_mpz_t(),w-1)||bits(x)>w;
  if(carry)x-=base;
  for(auto [idx,s]:table.at(offset+j)){
   const long c=s*factor;
   if(c>0)mpz_addmul_ui(out[idx].get_mpz_t(),x.get_mpz_t(),c);
   else if(c<0)mpz_submul_ui(out[idx].get_mpz_t(),x.get_mpz_t(),-c);
  }
 }
 ck(!carry&&nz<=len*words,"packed output exhausted");
}
static size_t aligned(size_t n){return ((n+GMP_NUMB_BITS-1)/GMP_NUMB_BITS)*GMP_NUMB_BITS;}
static size_t blockLimit(){static size_t limit=[](){const char*s=std::getenv("YAMA_PACK_BITS");return s?std::stoul(s):2200000000UL;}();return limit;}
static P crossPacked(const P&a,const P&b){
 if(a.empty()||b.empty())return {};
 if(bits(a)+bits(b)<1000000)return red(conv(a,b),phi,36);
 const size_t w=aligned(bits(a)+bits(b)+8);
 const size_t B=std::max<size_t>(1,std::min(std::max(a.size(),b.size()),blockLimit()/w));
 P out(36);const Z base=Z(1)<<w;
 for(size_t i=0;i<a.size();i+=B){
  const Pack A=packLimbs(a,i,B,w);
  for(size_t j=&a==&b?i:0;j<b.size();j+=B){
   if(&a==&b&&i==j){
    const Z z=A.z*A.z;addPacked(out,z,i+j,A.len+A.len-1,w,1,base);
   }else{
    const Pack C=packLimbs(b,j,B,w);
    const Z z=A.z*C.z;addPacked(out,z,i+j,A.len+C.len-1,w,&a==&b?2:1,base);
   }
  }
 }ambient(out);trim(out);return out;
}
static P triplePacked(const P&a,const P&b,const P&c){
 if(a.empty()||b.empty()||c.empty())return {};
 if(bits(a)+bits(b)+bits(c)<1000000)return crossPacked(crossPacked(a,b),c);
 const bool cube=&a==&b&&&b==&c;
 const size_t w=aligned(bits(a)+bits(b)+bits(c)+14);
 const size_t B=std::max<size_t>(1,std::min(std::max({a.size(),b.size(),c.size()}),blockLimit()/w));
 P out(36);const Z base=Z(1)<<w;
 for(size_t i=0;i<a.size();i+=B){
  const Pack A=packLimbs(a,i,B,w);
  for(size_t j=cube?i:0;j<b.size();j+=B){
   const Pack B0=cube&&i==j?Pack{0,A.len}:packLimbs(b,j,B,w);
   const Pack &F=cube&&i==j?A:B0;const Z ab=A.z*F.z;
   for(size_t k=cube?j:0;k<c.size();k+=B){
    const Pack C0=cube&&(k==i||k==j)?Pack{0,0}:packLimbs(c,k,B,w);
    const Pack &G=cube&&k==i?A:cube&&k==j?F:C0;
    const Z abc=ab*G.z;const long mult=cube?(i==k?1:(i==j||j==k?3:6)):1;
    addPacked(out,abc,i+j+k,A.len+F.len+G.len-2,w,mult,base);
   }
  }
 }ambient(out);trim(out);return out;
}
static P kmul(const P&a,const P&b){return crossPacked(a,b);}
static P emulDense(const P&a,const P&b){return red(conv(a,b),cubic,3);}
static P emul(const P&a,const P&b){
 if(!std::getenv("YAMA_TOOM_CUBIC")||bits(a)+bits(b)<1000000)return emulDense(a,b);
 ck(a.size()<=3&&b.size()<=3,"cubic operands");
 const Z zero=0;
 auto at=[&](const P&v,size_t j)->const Z&{return j<v.size()?v[j]:zero;};
 const Z &a0=at(a,0), &a1=at(a,1), &a2=at(a,2);
 const Z &b0=at(b,0), &b1=at(b,1), &b2=at(b,2);
 const Z c0=a0*b0,c4=a2*b2;
 const Z plus=(a0+a1+a2)*(b0+b1+b2);
 const Z minus=(a0-a1+a2)*(b0-b1+b2);
 const Z twice=(a0+2*a1+4*a2)*(b0+2*b1+4*b2);
 auto divex=[](Z x,unsigned den){ck(mpz_divisible_ui_p(x.get_mpz_t(),den),"exact Toom interpolation");
  mpz_divexact_ui(x.get_mpz_t(),x.get_mpz_t(),den);return x;};
 const Z c2=divex(plus+minus,2)-c0-c4, u=divex(plus-minus,2);
 const Z c3=divex(divex(twice-c0-4*c2-16*c4,2)-u,3),c1=u-c3;
 P out{c0+28*c3,c1+21*c3+28*c4,c2+21*c4};ambient(out);trim(out);return out;
}
static P kconj(const P&a,unsigned g){
 P b(63);for(size_t i=0;i<a.size();i++)b[i*g%63]+=a[i];return red(std::move(b),phi,36);
}
static P shift(P a,size_t t){a.insert(a.begin(),t,0);return a;}

static P readPartial(const std::string&path,unsigned n,unsigned&done){
 if(path.empty())return {};
 FILE*f=fopen(path.c_str(),"rb");if(!f)return {};
 unsigned nn=0;size_t k=0;
 ck(fscanf(f,"YAMA_P1 %u %u %zu",&nn,&done,&k)==3&&fgetc(f)=='\n'&&nn==n&&done>=1&&done<=4&&k<=36,"first norm partial header");
 P w(k);for(auto&x:w)ck(mpz_inp_raw(x.get_mpz_t(),f)>0,"first norm partial");
 ck(fgetc(f)==EOF&&!fclose(f),"first norm partial trailing");
 note("loaded first-norm summands",done);return w;
}
static void savePartial(const std::string&path,unsigned n,unsigned done,const P&v){
 if(path.empty())return;
 const std::string tmp=path+".part";FILE*f=fopen(tmp.c_str(),"wb");ck(f,"first norm partial open");
 ck(fprintf(f,"YAMA_P1 %u %u %zu\n",n,done,v.size())>0,"first norm partial header");
 for(const auto&x:v)ck(mpz_out_raw(f,x.get_mpz_t())>0,"first norm partial coordinate");
 ck(!fclose(f)&&!rename(tmp.c_str(),path.c_str()),"first norm partial replace");
 note("saved first-norm summands",done);
}
static P to63(P A,unsigned n,const std::string&cp){
 P a,b,c;
 for(size_t i=0;i<A.size();i+=3){a.push_back(std::move(A[i]));b.push_back(std::move(A[i+1]));c.push_back(std::move(A[i+2]));}
 P{}.swap(A);a=red(std::move(a),phi,36);b=red(std::move(b),phi,36);c=red(std::move(c),phi,36);
 const std::string part=cp.empty()?"":cp+".first";
 unsigned done=0;P W=readPartial(part,n,done);
 auto add=[&](P x,int scale,size_t shift,unsigned i){W=red(polyAdd(std::move(W),x,scale,shift),phi,36);savePartial(part,n,i,W);};
 if(done<1)add(triplePacked(a,a,a),1,0,1);
 if(done<2)add(triplePacked(b,b,b),1,1,2);
 if(done<3)add(triplePacked(c,c,c),1,2,3);
 if(done<4&&std::getenv("YAMA_MIX_SEQUENTIAL")){
  const std::string abpath=cp.empty()?"":cp+".ab";
  unsigned abdone=0;P ab=readPartial(abpath,n,abdone);
  if(!abdone){ab=crossPacked(a,b);savePartial(abpath,n,1,ab);note("saved separate mixed ab",bits(ab));}
  P abc=crossPacked(ab,c);
  if(std::getenv("YAMA_MIX_CHECK"))ck(abc==triplePacked(a,b,c),"exact dual mixed product");
  add(std::move(abc),-3,1,4);
 }else if(done<4)add(triplePacked(a,b,c),-3,1,4);
 return W;
}
static const auto& biTable(){
 static const auto R=[](){
  int t[5][3]={{1,0,0},{0,1,0},{0,0,1},{-1,3,0},{0,-1,3}};
  int u[5][3]={{1,0,0},{0,1,0},{0,0,1},{1,2,-1},{-1,-1,3}};
  std::vector<std::vector<std::pair<size_t,int>>> out(25);
  for(size_t j=0;j<5;j++)for(size_t i=0;i<5;i++)
   for(size_t b=0;b<3;b++)for(size_t a=0;a<3;a++)
    if(t[i][a]&&u[j][b])out[i+5*j].emplace_back(a+3*b,t[i][a]*u[j][b]);
  return out;
 }();return R;
}
static P bi(const P&aa,const P&bb){
 P a(13),b(13);
 for(size_t j=0;j<3;j++)for(size_t i=0;i<3;i++){
  if(i+3*j<aa.size())a[i+5*j]=aa[i+3*j];
  if(&aa!=&bb&&i+3*j<bb.size())b[i+5*j]=bb[i+3*j];
 }
 trim(a);trim(b);const P&c=&aa==&bb?a:b;
 if(a.empty()||c.empty())return {};
 P out(9);const auto&t=biTable();
 if(bits(a)+bits(c)<1000000){
  const P ab=conv(a,c);
  for(size_t i=0;i<ab.size();i++)for(auto [j,w]:t[i])out[j]+=ab[i]*w;
 }else{
  const size_t w=aligned(bits(a)+bits(c)+8);
  const size_t B=std::max<size_t>(1,std::min(std::max(a.size(),c.size()),blockLimit()/w));
  const Z base=Z(1)<<w;
  for(size_t i=0;i<a.size();i+=B){
   const Pack A=packLimbs(a,i,B,w);
   for(size_t j=&a==&c?i:0;j<c.size();j+=B){
    if(&a==&c&&i==j){
     const Z u=A.z*A.z;addPacked(out,u,i+j,A.len+A.len-1,w,1,base,t);
    }else{
     const Pack C=packLimbs(c,j,B,w);
     const Z u=A.z*C.z;addPacked(out,u,i+j,A.len+C.len-1,w,&a==&c?2:1,base,t);
    }
   }
  }
 }
 ambient(out);trim(out);return out;
}
static P timesVar(const P&v,bool varU){
 P w(9);const auto&t=biTable();
 for(size_t i=0;i<v.size();i++)
  for(auto [j,a]:t[i%3+5*(i/3)+(varU?5:1)])w[j]+=v[i]*a;
 ambient(w);trim(w);return w;
}
static P doubleNormTensor(P W,unsigned n=0,const std::string&cp=""){
 const P original=std::getenv("YAMA_TENSOR_CHECK")?W:P{};
 const int Z9[9][2][3]={{{1,0,0},{0,0,0}},{{0,0,0},{1,0,0}},{{-1,0,0},{0,1,0}},{{0,-1,0},{-1,0,1}},{{1,0,-1},{-1,1,0}},{{1,-1,0},{1,-1,0}},{{-1,1,0},{1,0,-1}},{{-1,0,1},{0,-1,0}},{{0,1,0},{-1,0,0}}};
 const int Z7[7][2][3]={{{1,0,0},{0,0,0}},{{0,0,0},{1,0,0}},{{-1,0,0},{0,1,0}},{{0,-1,0},{-1,0,1}},{{1,0,-1},{1,0,-1}},{{-1,0,1},{0,-1,0}},{{0,1,0},{-1,0,0}}};
 P ts(63),us(63),z(8),v(10);ts[7]=ts[56]=us[9]=us[54]=z[7]=v[9]=1;
 ts=k63(ts);us=k63(us);
 const P tpow[3]={{1},ts,kmul(ts,ts)},upow[3]={{1},us,kmul(us,us)};
 P basis[9][4];
 for(size_t j=0;j<3;j++)for(size_t i=0;i<3;i++){
  P h=kmul(tpow[i],upow[j]);basis[i+3*j][0]=h;
  basis[i+3*j][1]=kmul(h,z);basis[i+3*j][2]=kmul(h,v);
  basis[i+3*j][3]=kmul(basis[i+3*j][1],v);
 }
 P q[4]={P(9),P(9),P(9),P(9)};
 for(size_t k=0;k<36;k++){
  const auto& z0=Z9[4*k%9];const auto&v0=Z7[4*k%7];
  P control;
  for(size_t i=0;i<3;i++)for(size_t j=0;j<3;j++)
   for(size_t a=0;a<2;a++)for(size_t b=0;b<2;b++){
    const int c=z0[a][i]*v0[b][j];
    if(!c)continue;
    const size_t pos=i+3*j,f=a+2*b;
    control=polyAdd(std::move(control),basis[pos][f],c);
    if(k<W.size())q[f][pos]+=c*W[k];
   }
  P unit(k+1);unit[k]=1;ck(control==unit,"monomial tensor basis");
 }
 P{}.swap(W);for(auto &p:q){ambient(p);trim(p);}
 const P &a=q[0],&b=q[1],&c=q[2],&d=q[3];
 // First conjugate on z, leaving v; represent its norm as L0 + L1*v.
 P L0,L1;
 const std::string zpath=cp.empty()?"":cp+".z";
 unsigned zdone=0; P zw=readPartial(zpath,n,zdone);
 if(zdone){ck(zw.size()==18&&zdone<=3,"tensor partial shape");
  L0.assign(zw.begin(),zw.begin()+9); L1.assign(zw.begin()+9,zw.end());trim(L0);trim(L1);
 }
 auto saveZ=[&](unsigned i){
  P zz(18);
  for(size_t j=0;j<L0.size();j++)zz[j]=L0[j];
  for(size_t j=0;j<L1.size();j++)zz[j+9]=L1[j];
  savePartial(zpath,n,i,zz); note("saved z tensor partial",i);
 };
 auto square=[&](const P&A,const P&C){
  const P cc=bi(C,C);L0=polyAdd(std::move(L0),bi(A,A));L0=polyAdd(std::move(L0),cc,-1);
  L1=polyAdd(std::move(L1),bi(A,C),2);L1=polyAdd(std::move(L1),timesVar(cc,true));
 };
 if(zdone<1){square(a,c);saveZ(1);}
 if(zdone<2){square(b,d);saveZ(2);}
 if(zdone<3){
  const P cd=bi(c,d);L0=polyAdd(std::move(L0),timesVar(polyAdd(bi(a,b),cd,-1),false));
  P t0=polyAdd(bi(a,d),bi(b,c));t0=polyAdd(std::move(t0),timesVar(cd,true));
  L1=polyAdd(std::move(L1),timesVar(t0,false));saveZ(3);
 }
 for(auto &p:q)P{}.swap(p);
 note("tensor after z conjugation bits",std::max(bits(L0),bits(L1)));
 P R=polyAdd(bi(L0,L0),bi(L1,L1));R=polyAdd(std::move(R),timesVar(bi(L0,L1),true));
 P out(36);
 for(size_t j=0;j<R.size();j++)for(size_t k=0;k<basis[j][0].size();k++)
  if(basis[j][0][k]!=0)out[k]+=R[j]*basis[j][0][k];
 trim(out);
 if(!original.empty()){
  const P T=kmul(original,kconj(original,8));ck(out==kmul(T,kconj(T,55)),"old norms agree exactly");
 }
 return out;
}

static void saveStage(const std::string&name,unsigned n,int stage,const P&v){
 if(name.empty())return;
 const std::string temp=name+".part";
 FILE*f=fopen(temp.c_str(),"wb");ck(f!=nullptr,"stage open");
 ck(fprintf(f,"YAMA1 %u %d %zu\n",n,stage,v.size())>0,"stage header");
 for(const auto&x:v)ck(mpz_out_raw(f,x.get_mpz_t())>0,"stage coordinate");
 ck(!fclose(f)&&!rename(temp.c_str(),name.c_str()),"stage replacement");
 note("saved stage",stage);
}
static P readStage(const std::string&name,unsigned n,int&stage){
 if(name.empty())return {};
 FILE*f=fopen(name.c_str(),"rb");if(!f)return {};
 unsigned nv=0;size_t k=0;
 ck(fscanf(f,"YAMA1 %u %d %zu",&nv,&stage,&k)==3&&fgetc(f)=='\n'&&nv==n&&stage>=1&&stage<=5,"stage header");
 ck((stage==1&&k==189)||(stage==5&&k==3)||(stage>=2&&stage<=4&&k>0&&k<=36),"stage shape");
 P out(k);
 for(auto&x:out)ck(mpz_inp_raw(x.get_mpz_t(),f)>0,"stage input");
 ck(fgetc(f)==EOF&&!fclose(f),"stage close");
 note("loaded stage",stage);return out;
}

static P in_real_cubic(P W,unsigned n,int stage,const std::string&cp){
 if(stage==5)return W;
 if(stage<2){W=to63(std::move(W),n,cp);note("K63 bits",bits(W));saveStage(cp,n,2,W);if(!cp.empty())remove((cp+".first").c_str());}
 if(stage<=2){W=doubleNormTensor(std::move(W),n,cp);note("tensor after both conjugations bits",bits(W));saveStage(cp,n,4,W);}
 else if(stage==3){W=kmul(W,kconj(W,55));note("after 55 bits",bits(W));saveStage(cp,n,4,W);}
 W.resize(36);
 // E(t) basis eta^i t^j, index i+3j. Reconstruct all 36 rows to check extraction.
 int I[9]={0,1,2,3,4,5,7,9,28};
 int C[9][9]={{18,14,-82,34,26,-96,0,50,36},{0,-1,-1,10,11,-6,0,8,0},{0,-1,5,-2,-1,6,0,-4,0},{0,-8,28,-28,22,36,18,-14,-18},{0,1,4,-4,4,9,0,1,0},{0,1,-2,2,-2,-3,0,1,0},{0,14,20,-14,8,48,0,-28,-18},{0,5,-1,-5,-1,3,0,-4,0},{0,-1,-1,1,-1,-3,0,2,0}};
 P coef(9);for(size_t i=0;i<9;i++)for(size_t j=0;j<9;j++)if(C[i][j])coef[i]+=C[i][j]*W[I[j]];
 P eta(63),t(63);
 for(int i:{1,2,4,8,16,31,32,47,55,59,61,62})eta[i]=1;
 t[7]=t[56]=1;eta=k63(eta);t=k63(t);
 const P etas[3]={{1},eta,kmul(eta,eta)},ts[3]={{1},t,kmul(t,t)};

 P qs[9];
 for(unsigned j=0;j<3;j++)for(unsigned i=0;i<3;i++)qs[i+3*j]=kmul(etas[i],ts[j]);
 for(size_t i=0;i<36;i++){
  Z got=0;
  for(unsigned k=0;k<9;k++)if(i<qs[k].size()&&qs[k][i]!=0)got+=qs[k][i]*coef[k];
  ck(ambientEqual(got,18*W[i]),"E(t) projection");W[i]=0;
 }
 P{}.swap(W);ambient(coef);note("E(t) bits",bits(coef));
 const P a(coef.begin(),coef.begin()+3),b(coef.begin()+3,coef.begin()+6),c(coef.begin()+6,coef.end());
 const P d=polyAdd(a,c,3),u=polyAdd(polyAdd({},b,3),c,-1);
 const std::string finalPath=cp.empty()?"":cp+".final";
 unsigned done=0;P v=readPartial(finalPath,n,done);
 if(done<1){v=emul(a,polyAdd(emul(d,d),emul(b,u),-1));savePartial(finalPath,n,1,v);}
 if(done<2){v=polyAdd(std::move(v),emul(c,polyAdd(emul(b,d),emul(c,u),-1)));savePartial(finalPath,n,2,v);}
 if(done<3){v=polyAdd(std::move(v),emul(b,polyAdd(emul(b,b),emul(c,d),-1)),-1);savePartial(finalPath,n,3,v);}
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

static unsigned long mpow(unsigned long a,unsigned long e,unsigned long p){
 unsigned long r=1;while(e){if(e&1)r=r*a%p;a=a*a%p;e>>=1;}return r;
}
static std::vector<unsigned> splitPool(unsigned lo,unsigned hi){
 ck(lo>=190&&lo<=hi,"pool range");
 const unsigned first=lo+(190-lo%189)%189;
 if(first>hi)return {};
 const size_t K=(hi-first)/189+1;
 std::vector<uint8_t> a(K,1);unsigned sq=0;while((sq+1)<=hi/(sq+1))sq++;
 std::vector<uint8_t> small(sq+1,1);
 for(unsigned p=2;p<=sq;p++)if(small[p]){
  if(p<=sq/p)for(unsigned j=p*p;j<=sq;j+=p)small[j]=0;
  if(189%p==0)continue;
  unsigned long i=mpow(189%p,p-2,p)*((p-first%p)%p)%p;
  if(first+189*i<1UL*p*p)i+=p*((1UL*p*p-(first+189*i)+189UL*p-1)/(189UL*p));
  for(;i<K;i+=p)a[i]=0;
 }
 std::vector<unsigned> ps;for(size_t i=0;i<K;i++)if(a[i])ps.push_back(first+189*i);
 return ps;
}
static P poolA(const std::string&file,unsigned n,const Z&mod){
 if(file=="-"){
  const Z D=denominator(n);auto A=cleared(n,D,5);ambient(A);return A;
 }
 FILE*f=fopen(file.c_str(),"rb");ck(f!=nullptr,"folded stage-1 checkpoint open");
 unsigned nn=0;int stage=0;size_t k=0;
 ck(fscanf(f,"YAMA1 %u %d %zu",&nn,&stage,&k)==3&&fgetc(f)=='\n'&&nn==n&&stage==1&&k==189,"stage-1 harmonic input");
 P a(k);Z x;
 for(auto &y:a){ck(mpz_inp_raw(x.get_mpz_t(),f)>0,"harmonic digit input");mpz_tdiv_r(y.get_mpz_t(),x.get_mpz_t(),mod.get_mpz_t());}
 ck(fgetc(f)==EOF&&!fclose(f),"harmonic file consumed");return a;
}

static unsigned long directSplitNorm(const P&a,unsigned p){
 unsigned long w=0;
 for(unsigned long g=2;!w;g++){
  const auto y=mpow(g,(p-1)/189,p);
  if(mpow(y,63,p)!=1&&mpow(y,27,p)!=1)w=y;
 }
 ck(mpow(w,189,p)==1,"exact split primitive root");
 std::vector<unsigned long> coeff;for(const auto&v:a)coeff.push_back(mpz_fdiv_ui(v.get_mpz_t(),p));
 unsigned long R=1;
 for(unsigned j=1;j<189;j++)if(j%3&&j%7){
  const auto t=mpow(w,j,p);unsigned long b=0;
  for(int i=int(coeff.size())-1;i>=0;i--)b=(b*t+coeff[i])%p;
  R=R*b%p;
 }
 return R*mpow(18,9,p)%p;
}
static int runPool(int argc,char**argv){
 ck(argc==6,"--pool n folded-a-stage1-or-minus lo hi");
 const unsigned n=std::stoul(argv[2]),lo=std::stoul(argv[4]),hi=std::stoul(argv[5]);
 ck(n>=189&&n%189==0&&lo>n,"p>n");
 const auto ps=splitPool(lo,hi);if(ps.empty()){std::cout<<"empty pool"<<std::endl;return 0;}
 note("split primes",ps.size());
 P zs;for(auto p:ps)zs.emplace_back(p);const Z M=product(std::move(zs));poolMod=&M;note("pool modulus bits",bits(M));
 P a=poolA(argv[3],n,M);note("harmonic a mod M bits",bits(a));
 std::vector<std::pair<unsigned,unsigned long>> controls;
 for(auto p:{ps.front(),ps[ps.size()/2],ps.back()})controls.emplace_back(p,directSplitNorm(a,p));
 const P v=in_real_cubic(std::move(a),n,1,"");const Z &x=v[0],&y=v[1],&z=v[2];
 const Z B=28*z*z-x*y,C=y*y-z*(x+21*z),A=(x+21*z)*(x+21*z)-y*(21*y+28*z);
 const Z result=x*A+28*z*B+28*y*C;
 for(auto [p,v0]:controls){ck(mpz_fdiv_ui(result.get_mpz_t(),p)==v0,"independent full order-189 residue");note("independent residue prime",p);}
 Z G=gcd(M,result);
 note("pool gcd bits",bits(G));unsigned found=0;
 for(auto p:ps)if(mpz_divisible_ui_p(G.get_mpz_t(),p)){
  std::cout<<"HIT "<<p<<std::endl;
  mpz_divexact_ui(G.get_mpz_t(),G.get_mpz_t(),p);found++;
 }
 ck(G==1,"prime pool exponents");std::cout<<"pool hit count "<<found<<std::endl;return 0;
}
int main(int argc,char**argv){
 if(argc>1&&std::string(argv[1])=="--cubic-control"){
  ck(std::getenv("YAMA_TOOM_CUBIC"),"enable exact Toom test");
  const P a={(Z(1)<<510000)+3,-(Z(1)<<610000)+5,(Z(1)<<630000)-13};
  const P b={-(Z(1)<<550000)+19,(Z(1)<<665000)+29,(Z(1)<<730000)-41};
  ck(emul(a,b)==emulDense(a,b)&&emul(a,a)==emulDense(a,a),"Toom equals dense cubic quotient");
  note("cubic Toom controls PASS",2);return 0;
 }

 if(argc>1&&std::string(argv[1])=="--mixed-control"){
  for(unsigned bits:{360000,850000}){
   P a(36),b(36),c(36);
   for(unsigned i=0;i<36;i++){
    a[i]=(Z(1)<<(bits-37*i))+(i*i+49);if(i%3==1)a[i]=-a[i];
    b[i]=(Z(1)<<(bits-19*i))-(i*i*i+73);if(i%5==2)b[i]=-b[i];
    c[i]=(Z(1)<<(bits-101*i))+(103-i*i);if(i%7==2)c[i]=-c[i];
   }
   const P seq=crossPacked(crossPacked(a,b),c),fused=triplePacked(a,b,c);
   ck(seq==fused,"mixed sequential versus fused all coordinates");
   const P direct=red(conv(red(conv(a,b),phi,36),c),phi,36);
   ck(direct==seq,"mixed sequential versus dense all coordinates");note("mixed control PASS",bits);
  }
  return 0;
 }
if(argc>1&&std::string(argv[1])=="--pool")return runPool(argc,argv);
 const unsigned n=argc>1?std::stoul(argv[1]):1701;
 ck(n>=189&&n%189==0&&n<=234365481,"replay degree range");
 const unsigned threads=argc>2?std::stoul(argv[2]):4;
 ck(threads&&threads<=16,"worker bound");
 const Z D=denominator(n);note("D bits",bits(D));
 const std::string cp=argc>4?argv[4]:"";
 int stage=0;P A=readStage(cp,n,stage);
 if(!stage){A=cleared(n,D,threads);note("A bits",bits(A));saveStage(cp,n,1,A);stage=1;}
 A=in_real_cubic(std::move(A),n,stage,cp);note("E bits",bits(A));
 if(stage<5)saveStage(cp,n,5,A);

 if(argc>3){
  FILE*f=fopen(argv[3],"wb");ck(f!=nullptr,"output open");
  for(const auto&x:A)ck(mpz_out_raw(f,x.get_mpz_t())>0,"write coordinate");
  ck(!fclose(f),"output close");note("saved GMP raw a,b,c scaled by 18^3");
 }

 const Z h=cap(A,D);note("rough cap bits",bits(h));
 if(bits(h)<1024)std::cout<<"rough cap "<<h<<std::endl;
 if(n==189||n==1701||n==1750329)ck(h==1,"reference cap not 1");
}


