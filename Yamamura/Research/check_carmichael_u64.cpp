// All odd 3 <= m < 2^64 with lambda(m^2) | 4m, without an omega limit.
// g++ -O3 -std=c++17 Yamamura/Research/check_carmichael_u64.cpp -o /tmp/check-roots
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Root = std::uint64_t;
using Degree = __uint128_t;
constexpr Root limit = UINT64_MAX;
constexpr int sieve_limit = 100000;
constexpr int probe_limit = 10000;
std::array<bool, sieve_limit + 1> composite{};
std::vector<int> primes;
std::array<std::vector<unsigned char>, probe_limit + 1> nonsquare;
std::array<Root, 65> histogram{};
std::array<Root, 3> totals{}, extra{};
Root smallest_extra = limit, largest = 0;
int largest_probe = 0;

int powmod(int a, int e, int p) {
    int z = 1;
    while (e) {
        if (e & 1) z = z * a % p;
        a = a * a % p;
        e >>= 1;
    }
    return z;
}

void prepare() {
    for (int p = 2; p <= sieve_limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (int i = 2 * p; i <= sieve_limit; i += p) composite[i] = true;
        if (p < 5 || p > probe_limit) continue;
        std::vector<bool> squares(p);
        for (int i = 0; i < p; ++i) squares[i * i % p] = true;
        int a = 1;
        for (int r = 0; r < p - 1; ++r) {
            nonsquare[p].push_back(!squares[3 * (a + 1) % p]);
            a = 2 * a % p;
        }
    }
}

bool prime(Root p) {
    // p-1 | 4m and mp <= limit imply p(p-1) < 2^66.
    if (p < 2 || p > (Root(1) << 33)) throw std::logic_error("prime range");
    if (p <= sieve_limit) return !composite[p];
    for (Root r : primes) {
        if (r * r > p) return true;
        if (p % r == 0) return false;
    }
    throw std::logic_error("incomplete trial division");
}

// 0 = prefix, 1 = outside ThirdQuarter, 2 = a second-band witness.
int check(Root m) {
    if (m < 1284239) return 0;
    const Degree n = Degree(m) * m;
    const Root high = n >> 64;
    const int bits = high ? 128 - __builtin_clzll(high) : 64 - __builtin_clzll(Root(n));
    if ((n >> (bits - 3)) != 6) return 1;
    for (int p : primes) {
        if (p < 5) continue;
        if (p > probe_limit) break;
        const int r = int(n % (p - 1));
        if (!nonsquare[p][r]) continue;
        Degree b = n;
        while (b >= Degree(p)) b /= p;
        if (b != 2) continue;
        // Recheck the interval and Euler criterion directly. Division
        // avoids overflow at the upper endpoint 3 * p^e.
        Degree power = p;
        while (power <= n / (2 * p)) power *= p;
        const int a = 3 * (powmod(2, r, p) + 1) % p;
        if (power > n / 2 || power <= n / 3 || powmod(a, (p - 1) / 2, p) != p - 1)
            throw std::logic_error("witness mismatch");
        largest_probe = std::max(largest_probe, p);
        return 2;
    }
    throw std::runtime_error("unresolved root " + std::to_string(m));
}

// divs contains the even divisors d of 4m below floor(limit/m).
// Larger d can never be used, since the threshold only decreases.
void visit(Root m, Root prev, int depth, const std::vector<Root>& divs) {
    if (m > 1) {
        ++histogram.at(depth);
        const int method = check(m);
        ++totals[method];
        if (depth >= 8) {
            smallest_extra = std::min(smallest_extra, m);
            ++extra[method];
        }
        largest = std::max(largest, m);
    }
    const Root bound = limit / m;
    if (bound <= prev) return;
    for (Root d : divs) {
        const Root p = d + 1;
        if (p <= prev || p > bound || !prime(p)) continue;
        if (Degree(4) * m % d != 0 || m % p == 0) throw std::logic_error("invalid edge");
        const Root child = m * p;
        const Root y = limit / child;
        std::vector<Root> next;
        if (y > p) {
            for (Root x : divs) {
                if (x < y) next.push_back(x);
                if (x <= (y - 1) / p) next.push_back(p * x);
            }
        }
        visit(child, p, depth + 1, next);
    }
}
} // namespace

int main() {
    prepare();
    visit(1, 2, 0, {2, 4});
    for (unsigned k = 1; k < histogram.size(); ++k)
        if (histogram[k]) std::cout << "omega " << k << " count " << histogram[k] << '\n';
    std::cout << "total " << std::accumulate(totals.begin(), totals.end(), Root(0))
              << " largest " << largest << " smallest extra " << smallest_extra
              << " largest probe " << largest_probe << '\n';
    for (const auto& row : {totals, extra})
        std::cout << "prefix " << row[0] << " outside " << row[1] << " band2 " << row[2] << '\n';
    if (totals != std::array<Root, 3>{161, 13050672, 3859810} ||
        extra != std::array<Root, 3>{0, 13017309, 3850327})
        throw std::logic_error("unexpected totals");
}
