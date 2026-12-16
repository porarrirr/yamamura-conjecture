// Exact controls for the prime-square second-band lift. See odd-square-tame-zero.md.
// g++ -std=c++17 -O3 check_tame_digit.cpp -lgmpxx -lgmp -o /tmp/tame-digit
#include <gmpxx.h>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using U = std::uint64_t;
using Big = __uint128_t;
static_assert(sizeof(unsigned long) >= 8, "requires 64-bit unsigned long for GMP");
using V = std::vector<U>;
static void check(bool b) {
    if (!b) throw std::runtime_error("failed arithmetic check");
}

struct Field {
    U p;
    U mul(U a, U b) const { return Big(a)*b % p; }
    U power(U a, U b) const {
        U r = 1;
        for (; b; b /= 2, a = mul(a,a)) if (b & 1) r = mul(r,a);
        return r;
    }
    V inverses(const V &a) const {
        V b(a.size());
        U prod = 1;
        for (U i = 0; i < a.size(); ++i) {
            b[i] = prod;
            prod = mul(prod,a[i]);
        }
        check(prod != 0);
        U inv = power(prod,p-2);
        for (U i = a.size(); i-- > 0;) {
            b[i] = mul(b[i],inv);
            inv = mul(inv,a[i]);
        }
        return b;
    }

    // Exact convolution in radix 2^128. The shorter input has length < 2^24
    // and all coefficients are below p < 2^48, so no coefficient carries.
    static mpz_class pack(const V &a) {
        std::vector<Big> words(a.begin(),a.end());
        mpz_class x;
        mpz_import(x.get_mpz_t(),words.size(),-1,sizeof(Big),0,0,words.data());
        return x;
    }
    // Evaluate the two degree <= h polynomials at start,...,start+len-1
    // using their values at 0,...,h. These sets of nodes are disjoint.
    using Pair = std::pair<V,V>;
    Pair shift(const Pair &f, U start, U len) const {
        const U h = f.first.size()-1;
        check(h+1 < (U(1)<<24) && p < (U(1)<<48));
        V z(len+h), fact(h+1,1), scale(len,1);
        for (U i = 0; i < z.size(); ++i) z[i] = (start+p+i-h)%p;
        V inv = inverses(z);
        mpz_class kernel = pack(inv);
        for (U i = 0; i <= h; ++i) scale[0] = mul(scale[0],z[i]);
        for (U i = 1; i < len; ++i)
            scale[i] = mul(mul(scale[i-1],inv[i-1]),z[h+i]);
        for (U i = 1; i <= h; ++i) fact[i] = mul(fact[i-1],i);
        fact = inverses(fact);
        auto evaluate = [&](V a) {
            for (U i = 0; i <= h; ++i) {
                a[i] = mul(a[i],mul(fact[i],fact[h-i]));
                if ((h-i)%2 && a[i]) a[i] = p-a[i];
            }
            mpz_class product = pack(a)*kernel;
            std::vector<Big> words(a.size()+inv.size());
            mpz_export(words.data(),nullptr,-1,sizeof(Big),0,0,product.get_mpz_t());
            V out(len);
            for (U i = 0; i < len; ++i) out[i] = mul(words[h+i]%p,scale[i]);
            return out;
        };
        return {evaluate(f.first),evaluate(f.second)};
    }
    // H_c(x), using a block of size L. Require L a power of two and
    // c <= L^2. An initial block is evaluated at each origin L*i.
    U harmonic(U c, U L, U x) const {
        check(x < p && L && L <= (U(1)<<23) && !(L & (L-1)) && c <= L*L && c < p && 2*L+1 < p);
        Pair f{{1,L+1},{x,x}};
        U step = power(L,p-2), weight = x;
        for (U h = 1; h < L; h *= 2) {
            auto tail = shift(f,h+1,h);
            auto right = shift(f,mul(h,step),2*h+1);
            f.first.insert(f.first.end(),tail.first.begin(),tail.first.end());
            f.second.insert(f.second.end(),tail.second.begin(),tail.second.end());
            for (U i = 0; i <= 2*h; ++i) {
                f.second[i] = (mul(f.second[i],right.first[i])
                              +mul(weight,mul(f.first[i],right.second[i])))%p;
                f.first[i] = mul(f.first[i],right.first[i]);
            }
            weight = mul(weight,weight);
        }
        U a = 1, num = 0, den = 1;
        for (U i = 0; i < c/L; ++i) {
            num = (mul(num,f.first[i])+mul(den,mul(a,f.second[i])))%p;
            den = mul(den,f.first[i]);
            a = mul(a,weight);
        }
        for (U j = c/L*L+1; j <= c; ++j) {
            a = mul(a,x);
            num = (mul(num,j)+mul(a,den))%p;
            den = mul(den,j);
        }
        check(den != 0);
        return mul(num,power(den,p-2));
    }
};

static bool prime(U n) {
    if (n < 2) return false;
    for (U d = 2; d <= n/d; ++d) if (n%d == 0) return false;
    return true;
}
static U first_detector(U n) {
    for (U r = 5; r <= 1000; ++r) {
        if (!prime(r)) continue;
        U power = 1;
        while (power <= n/r) power *= r;
        Field f{r};
        if (n/power == 2 && f.power(3*(f.power(2,n)+1),(r-1)/2) == r-1) return r;
    }
    return 0;
}

static void sample(U q, U p, U L, U first) {
    Field f{p};
    check(q < (U(1)<<31) && p < (U(1)<<48));
    U n = q*q;
    check(prime(q) && prime(p) && q%2 && p >= 5 && 2*p <= n && n < 3*p);
    check(f.power(2,q) == p-1 && f.power(2,n) == p-1);
    U top = n;
    while (top >= 8) top /= 2;
    check(top == 6 && first_detector(n) == first);
    U c = n-2*p;
    U h = f.harmonic(c,L,p-2);
    mpz_class base(3), prime_p(p), mod = prime_p*prime_p, residue;
    mpz_powm(residue.get_mpz_t(),base.get_mpz_t(),prime_p.get_mpz_t(),mod.get_mpz_t());
    check((residue-3)%prime_p == 0);
    mpz_class fermat = (residue-3)/prime_p;
    U digit = (fermat.get_ui() + 4*h + 1)%p;
    // Independent split of H_(p-1)(-2) by reversing its complementary tail.
    U len = 1;
    while (len*len < p-1-c) len *= 2;
    U tail = f.harmonic(p-1-c,len,(p-1)/2);
    base = -2;
    mpz_class minus_two;
    mpz_powm(minus_two.get_mpz_t(),base.get_mpz_t(),prime_p.get_mpz_t(),mod.get_mpz_t());
    mpz_class diff = 1-minus_two-residue-prime_p*((h+2*tail)%p);
    check(diff%mod == 0 && digit != 0);
    std::cout << q << " " << p << " " << c << " " << h << " " << digit << std::endl;
}
int main() {
    std::cout << "GMP " << gmp_version << std::endl;
    Field f{1000003};
    U direct = 0, w = 1;
    for (U c = 0; c <= 65536; ++c) {
        if (c) {
            w = f.mul(w,f.p-2);
            direct = (direct+f.mul(w,f.power(c,f.p-2)))%f.p;
        }
        if (c <= 12 || c%1024 == 0 || c%1024 == 1023)
            check(f.harmonic(c,256,f.p-2) == direct);
    }
    std::cout << "q p c H_c digit" << std::endl;
    sample(5,11,2,0);
    sample(1286039,729130099363ULL,524288,223);
    sample(1287101,776299522939ULL,524288,233);
    sample(1288697,622969016771ULL,1048576,227);
}
