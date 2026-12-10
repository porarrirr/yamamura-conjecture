// Independent congruence audit of the final exact relative norm checkpoint.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=uint64_t; using W=__uint128_t; using V=std::vector<U>;
constexpr std::array<U,3> P={103418533ULL,438521581ULL,3999996379ULL};
static void ck(bool b,const char*s){if(!b)throw std::runtime_error(s);}
static U pow(U a,U e,U p){U v=1;for(;e;e>>=1){if(e&1)v=W(v)*a%p;a=W(a)*a%p;}return v;}
static std::array<V,3> read(const char*path,U stage){
 FILE*f=fopen(path,"rb");unsigned n,s;size_t k;
 ck(f&&fscanf(f,"YAMA1 %u %u %zu",&n,&s,&k)==3&&fgetc(f)=='\n'&&n==26040609&&s==stage&&k<=36,"checkpoint header");
 std::array<V,3> out;mpz_class x;
 for(U i=0;i<k;i++){
  ck(mpz_inp_raw(x.get_mpz_t(),f)>0,"raw checkpoint coordinate");
  for(U j=0;j<P.size();j++)out[j].push_back(mpz_fdiv_ui(x.get_mpz_t(),P[j]));
 }
 ck(fgetc(f)==EOF&&!fclose(f),"exactly consumed");return out;
}
static U ev(const V&a,U x,U p){U b=0;for(auto j=a.rbegin();j!=a.rend();++j)b=(W(b)*x+*j)%p;return b;}
int main(int argc,char**argv){
 ck(argc==3,"stage4 and stage5 checkpoint paths");
 const auto v=read(argv[1],4),w=read(argv[2],5);
 for(U j=0;j<P.size();j++){
  const U p=P[j];ck((p-1)%63==0,"split prime progression");
  for(U i=2;i<=p/i;i++)ck(p%i!=0,"prime check");
  U z=0;for(U g=2;!z;g++){const U x=pow(g,(p-1)/63,p);if(pow(x,21,p)!=1&&pow(x,9,p)!=1)z=x;}
  U ct=0;for(U k=1;k<63;k++)if(k%3&&k%7){
   const U x=pow(z,k,p);
   U t=18*18*18;for(U a:{1,2,4})t=W(t)*ev(v[j],pow(x,a,p),p)%p;
   U eta=0; for(U a:{1,2,4,8,16,31,32,47,55,59,61,62})eta=(eta+pow(x,a,p))%p;
   ck(w[j].size()==3&&t==ev(w[j],eta,p),"all three final conjugates must match the cubic norm");ct++;
  }
  ck(ct==36,"all primitive root conjugates");
  std::cout<<"p="<<p<<" checked "<<ct<<" exact final cubic fibers"<<std::endl;
 }
}
