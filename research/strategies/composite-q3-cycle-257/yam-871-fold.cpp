// Computes H_b modulo (p, X^9-1) using nine numerator/denominator pairs.
// Input pairs (prime p <= 10^6, 1 <= b < p) and output p and nine coefficients.
#include <cstdint>
#include <iostream>
#include <cassert>

using u64 = std::uint64_t;
using u128 = __uint128_t;
int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    u64 p, b;
    while (std::cin >> p >> b) {
        assert(p >= 5 && p <= 1000000 && b >= 1 && b < p);
        u64 rat = UINT64_MAX / p;
        // p odd: rat=floor(2^64/p), so the high-product quotient is exact
        // or one too small for all products below 2^64.
        auto red = [p,rat](u64 x) -> u64 {
            u64 r = x - ((u128(x)*rat)>>64)*p;
            return r >= p ? r-p : r;
        };
        std::cout << p;
        for (u64 j=0; j<9; ++j) {
            u64 a=0, m=1;
            for (u64 i=(j ? j : 9); i<=b; i+=9) {
                a=red(a*i+m);
                m=red(m*i);
            }
            u64 x=1;
            for (u64 e=p-2; e; e>>=1) {
                if (e&1) x=red(x*m);
                m=red(m*m);
            }
            std::cout << ' ' << red(a*x);
        }
        std::cout << '\n';
    }
}
