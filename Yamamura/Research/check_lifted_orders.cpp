// Integer certificate for Section 4 of lifted-order-sieve.md.
// g++ -std=c++17 -O3 check_lifted_orders.cpp -lgmpxx -lgmp -o check
#include <algorithm>
#include <gmpxx.h>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Z = mpz_class;
using Row = std::vector<std::uint64_t>;

static void require(bool ok) {
    if (!ok) throw std::runtime_error("certificate check failed");
}

static Z power(const Z &x, unsigned long k) {
    Z y;
    mpz_pow_ui(y.get_mpz_t(), x.get_mpz_t(), k);
    return y;
}

static Z modpow(const Z &x, const Z &k, const Z &n) {
    Z y;
    mpz_powm(y.get_mpz_t(), x.get_mpz_t(), k.get_mpz_t(), n.get_mpz_t());
    return y;
}

// Only discard proved composites. Probable primes are extra columns.
static bool keep(const Z &x, const Z &trial) {
    if (x < 2) return false;
    if (x == 2) return true;
    if (x > 2000 && gcd(x, trial) > 1) return false;
    return modpow(2, x - 1, x) == 1;
}

static std::vector<Z> candidates(const Z &q, unsigned a, unsigned long K, unsigned long J) {
    Z trial;
    mpz_primorial_ui(trial.get_mpz_t(), 2000);
    std::vector<Z> c;
    unsigned long scanned = 0;
    // Lift one primitive seventh root to the largest modulus.
    const Z n = power(q, 2*a);
    const Z r = modpow(3, (n/q)*((q-1)/7), n);
    require(r % q != 1 && modpow(r, 7, n) == 1);
    for (unsigned j = 1; j <= 2*a; ++j) {
        const Z D = power(q, j);
        const Z cutoff = D * (j == 2*a ? K : J);
        Z u = 1;
        for (unsigned i = 0; i < 7; ++i) {
            unsigned f = i == 0 ? 1 : 7;
            require((u % q == 1) == (f == 1));
            for (Z x = u; f*x <= cutoff; x += D) {
                if (x == 1) continue;
                ++scanned;
                if (keep(x, trial)) c.push_back(x);
            }
            u = (u*r) % D;
        }
    }
    std::sort(c.begin(), c.end());
    c.erase(std::unique(c.begin(), c.end()), c.end());
    std::cout << " scanned=" << scanned << " columns=" << c.size() << std::flush;
    return c;
}

static bool insert(Row &row, std::vector<Row> &basis) {
    for (size_t i = 0; i < row.size(); ++i)
        while (row[i] != 0) {
            auto &pivot = basis[64*i + __builtin_ctzll(row[i])];
            if (pivot.empty()) {
                pivot.swap(row);
                return true;
            }
            for (size_t j = i; j < row.size(); ++j) row[j] ^= pivot[j];
        }
    return false;
}

// In the first band test a possible squarefree support against square
// units. In the second band test the actual conductor columns instead.
static void matrix(const Z &q, unsigned a, const Z &n, unsigned h,
                   unsigned band, const std::vector<Z> &c) {
    const auto columns = band == 1 ? c.size() : 2*a;
    Z lo, hi;
    const Z lower = n/(band+1), upper = n/band;
    mpz_root(lo.get_mpz_t(), lower.get_mpz_t(), h);
    mpz_root(hi.get_mpz_t(), upper.get_mpz_t(), h);
    require(2 < lo && lo < hi && hi < 100000000);
    const unsigned l0 = lo.get_ui()+1, l1 = hi.get_ui();
    std::vector<bool> composite(l1-l0+1);
    for (unsigned d = 2; d*d <= l1; ++d)
        for (unsigned x = std::max(d*d, (l0+d-1)/d*d); x <= l1; x += d)
            composite[x-l0] = true;

    std::vector<Row> basis(columns);
    unsigned rank = 0, rows = 0, rejected = 0, last = 0;
    for (unsigned l = l0; l <= l1 && rank < columns; ++l) {
        if (composite[l-l0]) continue;
        Row row((columns+63)/64);
        bool unit = true;
        Z x = l-2;
        for (size_t i = 0; i < columns; ++i) {
            int s;
            if (band == 1) {
                s = mpz_kronecker_ui(c[i].get_mpz_t(), l);
            } else {
                const Z y = modpow(x, q, l);
                const Z product = (x-1)*(y-1);
                s = mpz_kronecker_ui(product.get_mpz_t(), l);
                x = y;
            }
            if (!s) { unit = false; break; }
            if (s == -1) row[i/64] |= UINT64_C(1) << (i%64);
        }
        if (!unit) { ++rejected; continue; }
        ++rows;
        last = l;
        if (insert(row, basis)) ++rank;
    }
    std::cout << " band=" << band << " h=" << h << " first=" << l0 << " last=" << last
              << " rows=" << rows << " rejected=" << rejected << " rank=" << rank << std::endl;
    require(rank == columns);
}

static void check(const Z &q, unsigned a, unsigned e, unsigned h) {
    const Z n = power(q, 2*a);
    const auto bits = mpz_sizeinbase(n.get_mpz_t(), 2);
    require(n >> (bits - 3) == 6);
    require(n / power(3, e) == 2);
    constexpr unsigned long K = 1UL << 18, J = 1UL << 14;
    require(J <= K && K < q);
    std::cout << "a=" << a << " K=" << K << " J=" << J << std::flush;
    const auto c = candidates(q, a, K, J);
    matrix(q, a, n, h, 1, c);
    matrix(q, a, n, h, 2, c);
}

int main() {
    const Z q = 7*power(2,92)+1;
    // Proth: every prime divisor is 1 modulo 2^92.
    require(q % 3 == 2 && modpow(3, (q-1)/2, q) == q-1);
    std::cout << "GMP " << gmp_version << '\n';
    check(q, 1, 119, 8);
    check(q, 6, 717, 43);
}
