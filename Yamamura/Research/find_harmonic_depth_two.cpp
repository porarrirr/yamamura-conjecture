// Exact modular census for odd squares m<q, q prime <= 50000.
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;
int main(){
 const U bound=50000;std::vector<bool> sieve(bound+1,true);
 sieve[0]=sieve[1]=false;
 for(U j=2;j*j<=bound;++j)if(sieve[j])for(U k=j*j;k<=bound;k+=j)sieve[k]=false;
 U count=0,ones=0,twos=0;
 for(U q=11;q<=bound;q+=2)if(sieve[q]){
  const U Q=q*q;std::vector<U> v(q);v[1]=1;U H=0,s=3;
  for(U j=1;j<q;++j){
   if(j>1)v[j]=q-(q/j)*v[q%j]%q;
   U b=(j*v[j]-1)/q;
   H=(H+v[j]*(Q+1-q*b))%Q;
   if(j!=s*s)continue;
   ++count;s+=2;
   if(H%q==0)++ones;
   if(H==0){++twos;std::cout<<"candidate "<<q<<" "<<j<<'\n';}
  }
 }
 std::cout<<"tested "<<count<<" depth_at_least_one "<<ones<<" depth_at_least_two "<<twos<<'\n';
}
