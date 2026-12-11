// Exhaustively test the fixed-conductor odd-valuation sector on [L, R).
// Input: positive R49/491 in hexadecimal, from the independent exact norm.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using U = unsigned long;
static_assert(std::numeric_limits<U>::digits >= 64);

Z product(const std::vector<U>& v, size_t first, size_t last) {
  if (last-first < 16) {
    Z z = 1;
    for (; first < last; ++first) z *= v[first];
    return z;
  }
  size_t mid = (first+last)/2;
  return product(v,first,mid)*product(v,mid,last);
}

int main(int argc, char** argv) {
  if (argc != 4) return 2;
  std::string s;
  if (!(std::ifstream(argv[1]) >> s)) return 2;
  const Z n(s,16);
  const U L = std::stoul(argv[2]), R = std::stoul(argv[3]);
  if (n <= 0 || L < 5 || L >= R || R > 1000000000000UL) return 2;
  U limit = std::sqrt(static_cast<long double>(R));
  while (limit*limit < R) ++limit;
  std::vector<bool> base(limit+1,true);
  std::vector<U> primes;
  for (U p=2; p<=limit; ++p) if (base[p]) {
    primes.push_back(p);
    if (p<=limit/p) for (U x=p*p; x<=limit; x+=p) base[x]=false;
  }

  U total = 0;
  std::vector<U> batch;
  auto flush = [&]() {
    if (batch.empty()) return;
    const Z m = product(batch,0,batch.size());
    Z g;
    mpz_gcd(g.get_mpz_t(),n.get_mpz_t(),m.get_mpz_t());
    if (g!=1) for (U p : batch) if (mpz_divisible_ui_p(g.get_mpz_t(),p)) {
      Z q = n;
      unsigned int v = 0;
      do { q /= p; ++v; } while (mpz_divisible_ui_p(q.get_mpz_t(),p));
      std::cout << "hit " << p << " " << v << std::endl;
    }
    total += batch.size();
    batch.clear();
  };
  constexpr U width = 2000000;
  for (U lo=L; lo<R; lo+=width) {
    const U hi = std::min(R,lo+width);
    std::vector<char> prime(hi-lo,1);
    for (U p : primes) {
      const U first = std::max(p*p, ((lo+p-1)/p)*p);
      for (U x=first; x<hi; x+=p) prime[x-lo]=0;
    }
    for (U p=lo+(5+6-lo%6)%6; p<hi; p+=6) if (prime[p-lo]) {
      const U r = p%7;
      if (r==1 || r==2 || r==4) {
        batch.push_back(p);
        if (batch.size()==4096) flush();
      }
    }
    if ((lo-L)%100000000==0) {
      flush();
      std::cout << "through " << hi << " " << total << std::endl;
    }
  }
  flush();
  std::cout << "done " << R << " " << total << std::endl;
}
