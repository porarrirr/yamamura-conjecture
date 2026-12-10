// Independent dense Horner and direct folding for the explicit prime witnesses.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;

static u64 mul(u64 a, u64 b, u64 m) {
    return static_cast<u64>(static_cast<u128>(a) * b % m);
}
int main(int argc, char** argv) {
    if (argc != 4) throw std::invalid_argument("usage: CHECK q p lifted_root");
    const u64 q = std::stoull(argv[1]), p = std::stoull(argv[2]), r = std::stoull(argv[3]);
    if (q < 3 || p > 4000000000ULL || q > 10000 || p <= q*q || r >= p*p)
        throw std::invalid_argument("out of replay bounds");
    const u64 n = q*q, m = p*p;
    std::vector<u64> inv(n+1), coeff(q);
    inv[1] = 1;
    coeff[0] = 1;
    for (u64 j=1;j<=n;++j) {
        if (j>1) {
            const u64 k=m%j;
            if (!k || !inv[k]) throw std::logic_error("nonunit");
            inv[j] = m-mul(m/j,inv[k],m);
        }
        if (j==1 || j==n || j%193==0)
            if (mul(inv[j],j,m)!=1) throw std::logic_error("inverse");
        coeff[j%q] = static_cast<u64>((static_cast<u128>(coeff[j%q])+inv[j])%m);
    }
    u64 value=0;
    for (u64 j=n;j>0;--j)
        value=mul(static_cast<u64>((static_cast<u128>(value)+inv[j])%m),r,m);
    std::cout << (value+1)%m << '\n';
    for (u64 j=0;j<q;++j) std::cout << coeff[j] << (j+1==q?'\n':' ');
}
