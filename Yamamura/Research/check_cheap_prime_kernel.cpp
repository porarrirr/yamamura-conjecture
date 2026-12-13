// Fixed-degree certificate using only exact integer moduli and trial primality.
// g++ -O3 -std=c++17 check_cheap_prime_kernel.cpp -o /tmp/cheap-kernel
// /tmp/cheap-kernel 1284263
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;

static bool prime(u64 x) {
    if (x < 2 || (x % 2 == 0 && x != 2)) return false;
    for (u64 d = 3; d <= x / d; d += 2)
        if (x % d == 0) return false;
    return true;
}

static bool square(u64 n) {
    u64 lo = 0, hi = UINT64_C(1) << 32;
    while (hi - lo > 1) {
        u64 m = lo + (hi-lo)/2;
        if (u128(m)*m <= n) lo = m; else hi = m;
    }
    return u128(lo)*lo == n;
}

static int jacobi(u64 a, u64 l) {
    int s = 1;
    a %= l;
    while (a) {
        while (!(a & 1)) {
            a >>= 1;
            if ((l % 8 == 3) || (l % 8 == 5)) s = -s;
        }
        if ((a % 4 == 3) && (l % 4 == 3)) s = -s;
        u64 t = a;
        a = l % a;
        l = t;
    }
    return l == 1 ? s : 0;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const u64 q = std::strtoull(argv[1], nullptr, 10);
    constexpr u64 limit = 10000000;
    if (q < 1284239 || u128(q)*q > (std::numeric_limits<u64>::max()-1)/limit ||
        !prime(q)) return 2;
    const u64 n = q*q;
    u64 m = 1;
    while (m <= n/2) m *= 2;
    if (!(6*m < 4*n && 4*n < 7*m)) return 2;
    std::vector<u64> ps;
    for (u64 k=8; k<=limit; k+=8) {
        if (k%3 != 2 && !square(k*n+1)) ps.push_back(k*n+1);
    }
    std::cout << "initial candidate integers " << ps.size() << "\n";
    for (u64 l = (n/2+1)|1, used=0; !ps.empty() && l<n && used<120; l+=2) {
        if (!prime(l)) continue;
        ++used;
        std::vector<u64> next;
        for (u64 p : ps) if (jacobi(p,l) == 1) next.push_back(p);
        ps.swap(next);
        std::cout << l << " survivors " << ps.size() << "\n";
    }
    if (!ps.empty()) return 1;
    std::cout << "q=" << q << ": every nontrivial cheap square kernel excluded\n";
}
