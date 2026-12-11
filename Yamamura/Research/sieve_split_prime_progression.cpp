// Write all primes <= limit congruent to 1 mod odd d as little-endian uint64.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using U = std::uint64_t;

U inverse(U a, U l) {
  std::int64_t s = 0, t = 1, r = l, v = a;
  while (v) {
    auto q = r / v;
    auto tmp = t;
    t = s - q * t;
    s = tmp;
    tmp = v;
    v = r - q * v;
    r = tmp;
  }
  if (r != 1) throw std::runtime_error("nonunit");
  return (s % std::int64_t(l) + std::int64_t(l)) % std::int64_t(l);
}

U power(U a, U k, U p) {
  U x = 1;
  while (k) {
    if (k & 1) x = x*a%p;
    k >>= 1;
    a = a*a%p;
  }
  return x;
}

// An independent, complete lower-packet zero tally for q=83 only.
// Inputs p are the proven primes in the 1 mod 83 progression.
unsigned split83_roots(U p) {
  constexpr U q = 83, n = q*q;
  std::vector<U> c(q);
  U b = n, a = 0;
  while (b >= p) { b /= p; ++a; }
  c[0] = (a == 0);
  std::vector<U> inv(b+1);
  inv[1] = 1;
  for (U j = 1; j <= b; ++j) {
    if (j > 1) inv[j] = p - (p/j)*inv[p%j]%p;
    U &slot = c[j % q];
    slot += inv[j];
    if (slot >= p) slot -= p;
  }
  U z = 1;
  for (U g = 2; z == 1 && g < p; ++g)
    z = power(g,(p-1)/q,p);
  if (z == 1 || power(z,q,p) != 1)
    throw std::runtime_error("order-q generator not found");
  unsigned answer = 0;
  U u = 1;
  for (U j = 1; j < q; ++j) {
    u = u*z%p;
    U v = c[q-1];
    for (U i = q-1; i; --i) v = (v*u+c[i-1])%p;
    if (!v) ++answer;
  }
  return answer;
}

int main(int argc, char** argv) {
  if (argc != 3 && argc != 4) return 2;
  const bool roots = argc == 4;
  if (roots && std::string(argv[3]) != "lower83") return 2;
  const U d = std::stoull(argv[1]), limit = std::stoull(argv[2]);
  if (!(d & 1) || d > 1'000'000 || !d || limit < 2 ||
      limit > 1'000'000'000'000ULL) return 2;
  if (roots && (d != 83 || limit > 1'000'000'000ULL)) return 2;
  const U step = 2 * d;
  U root = std::sqrt(double(limit));
  while ((root + 1) * (root + 1) <= limit) ++root;
  while (root * root > limit) --root;
  std::vector<bool> sieve(root + 1, true);
  struct Rule { U l, start, residue; };
  std::vector<Rule> rules;
  for (U l = 2; l <= root; ++l) {
    if (!sieve[l]) continue;
    if (l*l <= root)
      for (U j = l*l; j <= root; j += l) sieve[j] = false;
    if (step % l)
      rules.push_back({l, (l*l - 1 + step - 1)/step,
                          l - inverse(step % l, l)});
  }
  auto write = [](U p) {
    char b[8];
    for (unsigned j = 0; j < 8; ++j)
      b[j] = static_cast<char>((p >> (8 * j)) & 255);
    std::cout.write(b, 8);
  };
  std::ios::sync_with_stdio(false);
  if (d == 1) write(2);
  U prime_count = 0;
  constexpr U width = 1 << 20;
  const U end = (limit - 1)/step + 1;
  for (U lo = 1; lo < end; lo += width) {
    const U hi = std::min(end, lo + width);
    std::vector<std::uint8_t> alive(hi - lo, 1);
    for (const auto& [l, start, residue] : rules) {
      const U j = std::max(lo, start);
      U m = j + (residue + l - j % l) % l;
      for (; m < hi; m += l) alive[m-lo] = 0;
    }
    for (U j = lo; j < hi; ++j) if (alive[j-lo]) {
      const U p = step*j+1;
      ++prime_count;
      if (roots) {
        unsigned tally = split83_roots(p);
        if (tally) std::cout << p << ' ' << tally << '\n';
      } else write(p);
    }
  }
  if (roots) std::cout << "primes " << prime_count << '\n';
  return !std::cout;
}
