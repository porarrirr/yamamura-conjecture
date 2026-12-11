// Exact finite controls for the constant-free seed norm. C++17, no packages.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using I=std::uint64_t;
using V=std::vector<I>;
static void check(bool b,const char *s){if(!b)throw std::runtime_error(s);}
static I pw(I a,I e,I p){I x=1;while(e){if(e%2)x=x*a%p;a=a*a%p;e/=2;}return x;}
static bool prime(I p){if(p<2)return false;for(I j=2;j<=p/j;++j)if(p%j==0)return false;return true;}
static bool q3(I m){I a=1;while(2*a<=m)a*=2;return 6*a<=4*m&&4*m<7*a;}
static void trim(V& a){while(!a.empty()&&!a.back())a.pop_back();}
static I res(V a,V b,I p){
  trim(a);trim(b);I out=1;
  while(!b.empty()&&b.size()>1){
    const I m=a.size()-1,n=b.size()-1;
    if((m&n&1)!=0)out=(p-out)%p;
    const I z=b.back(),inv=pw(z,p-2,p);
    while(a.size()>=b.size()){
      I k=a.size()-b.size(),u=a.back()*inv%p;
      for(I j=0;j<n;++j)a[k+j]=(a[k+j]+p-u*b[j]%p)%p;
      a.pop_back();trim(a);
    }
    if(a.empty())return 0;
    out=out*pw(z,m+1-a.size(),p)%p;
    a.swap(b);
  }
  return b.empty()?0:out*pw(b[0],a.size()-1,p)%p;
}
static I field(I m,I p){
  V b(m+1), inv(m+1);inv[1]=1;
  for(I j=1;j<=m;++j){if(j>1)inv[j]=p-(p/j)*inv[p%j]%p;b[j]=inv[j];}
  // Subtract b[m]*(X+...+X^m), then reduce at the monic geometric polynomial.
  for(I j=1;j<m;++j)b[j]=(b[j]+p-b[m])%p;
  b.pop_back();const I c=b.back();
  for(I& x:b)x=(x+p-c)%p;
  return res(V(m,1),std::move(b),p);
}
// Independent: determinant on the full cyclic algebra, then divide by the
// eigenvalue at 1. Over Z/8 the matrix is a permutation modulo 2.
static I circ(const V& b,I p){
  const I m=b.size();std::vector<V> a(m,V(m));I s=0;
  for(I x:b)s=(s+x)%p;
  check(s!=0&&(p!=8||s%2),"circulant value at 1 must be a unit");
  for(I i=0;i<m;++i)for(I j=0;j<m;++j)a[i][j]=b[(i+m-j)%m];
  I u=1;
  for(I i=0;i<m;++i){
    I r=i;while(r<m&&(!a[r][i]||(p==8&&a[r][i]%2==0)))++r;
    if(r==m){check(p!=8,"unexpected singular dyadic control");return 0;}
    if(r!=i){a[r].swap(a[i]);u=(p-u)%p;}
    I q=a[i][i], qi=p==8?q:pw(q,p-2,p);
    u=u*q%p;
    for(I j=i+1;j<m;++j)if(a[j][i]){
      I z=a[j][i]*qi%p;
      for(I k=i+1;k<m;++k)a[j][k]=(a[j][k]+p-z*a[i][k]%p)%p;
    }
  }
  return u*(p==8?s:pw(s,p-2,p))%p;
}
static I dyadic(I m){
  I a=1;while(2*a<=m)a*=2;V b(m);
  for(I j=1;j<=m;++j){I t=j,d=a;while(t%2==0){t/=2;d/=2;}b[j%m]=d*(t%8)%8;}
  check(a>=8,"dyadic control threshold");
  const I want=4*m<5*a?3:4*m<6*a?7:4*m<7*a?1:5;
  const I got=circ(b,8);check(got==want,"dyadic quartile formula");return got;
}
int main(){
  for(I m=9;m<=255;m+=2)dyadic(m);
  std::cout<<"124 odd-degree mod-8 direct circulant determinants PASS\n";
  I controls=0, seeds=0, q3seeds=0;
  for(I s=3;s<=81;s+=2){
    const I m=s*s;I p=m+2, count=0;
    for(;p<m+2000;p+=2)if(prime(p)){
      I u=field(m,p);
      if(s<=11){
        V b(m);for(I j=1;j<=m;++j)b[j%m]=pw(j,p-2,p);
        I sum=0;for(I v:b)sum=(sum+v)%p;
        if(sum){check(circ(b,p)==u,"field direct cyclic determinant");++controls;}
      }
      ++count;
      if(pw(u,(p-1)/2,p)==p-1){
        std::cout<<"seed "<<s<<" m "<<m<<" q3 "<<q3(m)<<" q "<<p<<" unit "<<u<<" trials "<<count<<'\n';
        ++seeds;if(q3(m))++q3seeds;break;
      }
    }
    check(p<m+2000,"no certificate for seed");
  }
  std::cout<<"field determinant controls="<<controls<<" certified seeds="<<seeds<<" Q3 seeds="<<q3seeds<<'\n';
}
