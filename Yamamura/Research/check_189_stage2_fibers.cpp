// Independent primitive-root replay of the first exact relative norm.
#include <gmpxx.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=uint64_t;
using W=__uint128_t;
using V=std::vector<U>;
static void ck(bool b,const char*s){if(!b)throw std::runtime_error(s);}
static U pow(U a,U e,U p){U v=1;for(;e;e>>=1){if(e&1)v=W(v)*a%p;a=W(a)*a%p;}return v;}
static V read(const char* path,U n,U stage,size_t sz,U p){
 FILE*f=fopen(path,"rb");unsigned a,b;size_t k;
 ck(f&&fscanf(f,"YAMA1 %u %u %zu",&a,&b,&k)==3&&fgetc(f)=='\n'&&a==n&&b==stage&&k<=sz,"checkpoint header");
 V out(k);mpz_class x;
 for(auto&v:out){ck(mpz_inp_raw(x.get_mpz_t(),f)>0,"read coordinate");v=mpz_fdiv_ui(x.get_mpz_t(),p);}
 ck(fgetc(f)==EOF&&!fclose(f),"exactly consumed");return out;
}
static U ev(const V&a,U x,U p){U b=0;for(auto j=a.rbegin();j!=a.rend();++j)b=(W(b)*x+*j)%p;return b;}
int main(int c,char**v){
 ck(c==3,"exact stage1 and stage2 paths");
 for(U p:{103418533ULL,438521581ULL,3999996379ULL}){
  ck((p-1)%189==0,"split-control congruence");
  for(U i=2;i<=p/i;i++)ck(p%i!=0,"prime");
  const V a=read(v[1],26040609,1,189,p),w=read(v[2],26040609,2,36,p);
  U z=0;for(U g=2;!z;g++){U x=pow(g,(p-1)/189,p);if(pow(x,63,p)!=1&&pow(x,27,p)!=1)z=x;}
  U j=0;
  for(U k=1;k<=63;k++)if(k%3&&k%7){
    U x=pow(z,k,p),t=1;
    for(U h=0;h<3;h++){t=W(t)*ev(a,pow(z,k+63*h,p),p)%p;}
    ck(t==ev(w,pow(x,3,p),p),"direct three-root fiber agrees");
    j++;
  }
  ck(j==36,"all primitive fibers");std::cout<<"p="<<p<<" all "<<j<<" direct norm fibers agree"<<std::endl;
 }
}
