// Output all primes p = 1 mod 33 in [lo,hi] using an exact segmented sieve.
// p is odd throughout the certified range, so p = 1 mod 66.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  const long long hi = std::atoll(argv[1]), lo = std::atoll(argv[2]);
  if (lo < 3 || hi < lo || hi > 1000000000000LL) return 2;
  long long rt = std::sqrt(hi);
  while ((rt+1)*(rt+1) <= hi) ++rt;
  while (rt*rt > hi) --rt;
  std::vector<char> first(rt+1);
  std::vector<int> primes;
  for (int p=2; p<=rt; ++p) if (!first[p]) {
    primes.push_back(p);
    if (p<=rt/p)
      for (int k=p*p; k<=rt; k+=p) first[k]=1;
  }
  const long long width=1000000;
  std::vector<char> marked(width);
  for (long long l=lo; l<=hi; l+=width) {
    const long long r=std::min(l+width-1,hi);
    std::fill(marked.begin(),marked.end(),0);
    for (long long p:primes) {
      if (p*p>r) break;
      long long x=std::max(p*p,((l+p-1)/p)*p);
      for (; x<=r; x+=p) marked[x-l]=1;
    }
    for (long long x=l+(1-l%66+66)%66; x<=r; x+=66)
      if (!marked[x-l]) std::printf("%lld\n",x);
  }
}
