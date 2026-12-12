#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
int main(int argc,char**argv) {
 if(argc!=2)return 2;
 const uint64_t bound=std::strtoull(argv[1],nullptr,10);
 const uint64_t lim=std::sqrt((long double)bound)+1, width=1<<20;
 std::vector<bool> s(lim+1,true);std::vector<uint64_t> ps;
 for(uint64_t p=2;p<=lim;++p)if(s[p]){ps.push_back(p);if(p<=lim/p)for(uint64_t k=p*p;k<=lim;k+=p)s[k]=false;}
 bool square[79]={}; for(uint64_t r=1;r<79;++r)square[(r*r)%79]=true;
 std::vector<uint8_t> v(width,1);
 std::vector<uint32_t> out;out.reserve(1<<15);
 if(bound>4294967295ULL)return 2;
 for(uint64_t a=2;a<=bound;a+=width) {
   const uint64_t b=std::min(bound,a+width-1);
   std::fill(v.begin(),v.begin()+b-a+1,1);
   for(auto p:ps){if(p>b/p)break; const uint64_t k0=std::max(p*p,(a+p-1)/p*p);for(uint64_t k=k0;k<=b;k+=p)v[k-a]=0;}
   out.clear();
   for(uint64_t k=a+(1+3-a%3)%3;k<=b;k+=3)
     if(v[k-a] && k%79 && !square[k%79])out.push_back(k);
   if(!out.empty() && std::fwrite(out.data(),sizeof(uint32_t),out.size(),stdout)!=out.size())return 1;
 }
}
