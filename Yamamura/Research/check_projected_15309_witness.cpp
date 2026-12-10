// Dense independent inverse-recurrence and radix-three replay at n=15309^2.
// Compile: g++ -O3 -std=c++17 check_projected_15309_witness.cpp -o /tmp/check-projected-15309
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=uint64_t;
using W=__uint128_t;
static constexpr U n=234365481,N=4782969,p=2219297617,z=936213578,M=p*p;
static void ck(bool b,const char*s){if(!b)throw std::runtime_error(s);}
static U add(U x,U y){const U v=x+y;return v>=p?v-p:v;}
static U mul(U x,U y){return x*y%p;}
static U power(U a,U e){U s=1;while(e){if(e&1)s=mul(s,a);a=mul(a,a);e>>=1;}return s;}
static U eval(const std::vector<uint32_t>&a,U x){
 U s=0;for(size_t i=a.size();i>0;--i)s=add(mul(s,x),a[i-1]);return s;
}
int main(){
 ck(n==15309ULL*15309ULL&&n==49*N&&N==4782969,"degree and odd sector");
 ck(p>n&&p%3==1&&p%7==5,"prime and parity sector");
 for(U t=2;t<=p/t;t++)ck(p%t!=0,"p prime");
 ck(power(z,N)==1&&power(z,N/3)!=1,"exact projected order");
 std::vector<uint32_t> inv(n+1),a(N);
 inv[1]=1;a[0]=1;a[1]=1;
 for(U k=2,j=2;k<=n;k++,j++){
  if(j==N)j=0;
  inv[k]=p-(p/k)*inv[p%k]%p;
  a[j]=add(a[j],inv[k]);
 }
 const U at0=eval(a,1),at1=eval(a,z),at2=eval(a,power(z,2)),at3=eval(a,power(z,3));
 ck(at1==0,"direct polynomial evaluation at witness");
 for(U i=1,j=0;i<N;i++){
  U place=N/3;
  while(j>=2*place&&place){j-=2*place;place/=3;}
  ck(place!=0,"ternary permutation");
  j+=place;if(i<j)std::swap(a[i],a[j]);
 }
 const U q=power(z,N/3),qq=mul(q,q);ck(add(add(1,q),qq)==0&&q!=1,"radix-3 Fourier twiddles");
 for(U len=3;len<=N;len*=3){
  const U t=len/3,w=power(z,N/len);
  std::vector<uint32_t> tw(t),tt(t);
  for(U i=0,b=1;i<t;i++,b=mul(b,w)){tw[i]=b;tt[i]=mul(b,b);}
  for(U j=0;j<N;j+=len)for(U i=0;i<t;i++){
   const U u=a[j+i],v=mul(a[j+i+t],tw[i]),r=mul(a[j+i+2*t],tt[i]);
   a[j+i]=add(add(u,v),r);
   a[j+i+t]=add(add(u,mul(q,v)),mul(qq,r));
   a[j+i+2*t]=add(add(u,mul(qq,v)),mul(q,r));
  }
 }
 ck(a[0]==at0&&a[1]==at1&&a[2]==at2&&a[3]==at3,"independent direct evaluation sanity");
 U zeros=0;for(U j=1;j<N;j++)if(a[j]==0){++zeros;ck(j==1,"another projected station");}
 ck(zeros==1,"singleton projected mask");
 std::cout<<"projected evaluations "<<N-1<<", singleton index 1"<<std::endl;
 U w=0;
 for(U k=n;k>0;k--){
  const U r=inv[k],err=(U(W(k)*r%M));const U lift=U(W(r)*((W(M)+2-err)%M)%M);
  w=U(W(z)*(W(w)+lift)%M);
 }
 w=(w+1)%M;
 ck(w==38603528ULL*p,"exact independent Hensel-inverse depth digit");
 std::cout<<"n="<<n<<" p="<<p<<" order="<<N<<" z="<<z<<" depth1Digit="<<w/p<<" oddDiscriminantParity=1"<<std::endl;
}
