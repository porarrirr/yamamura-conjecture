// Exact safe-prime enumeration; only integer operations for certificate.
#include <cstdint>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <cassert>
int main(int argc,char**argv){
  uint64_t B=argc>1?std::stoull(argv[1]):1000000000ULL;
  assert(B>=11 && B<=1000000000ULL);
  // a[i] records primality of 2*i+1; only odd numbers are stored.
  std::vector<bool> a((B+1)/2,true); a[0]=false;
  for(uint64_t p=3;p<=B/p;p+=2) if(a[p/2])
    for(uint64_t k=p*p;k<=B;k+=2*p) a[k/2]=false;
  uint64_t count=0,last=0,large=0;
  for(uint64_t r=5;r<=(B-1)/2;r+=4)
    if(a[r/2] && a[r]) { // (2*r+1)/2 (integer division) is r
      ++count; last=2*r+1; if(r>=50) ++large;
    }
  // For p<=10^9: ln(p)<21 and ln(3/2)>2/5.
  // For r>=50: (r-1)/(2r)>=49/100.
  // Therefore mu >= 49*large/5250 and survivor bound <=5250/(5250+49*large).
  std::cout<<"B="<<B<<" pairs="<<count<<" last="<<last<<" r>=50="<<large<<"\n";
  std::cout<<"certified survivor bound <= "<<5250<<"/"<<5250+49*large<<"\n";
}
