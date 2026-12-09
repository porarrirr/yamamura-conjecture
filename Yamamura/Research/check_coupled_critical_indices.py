"""Exact modular controls for the pair-coupled cross-index; Python 3, stdlib only."""
from math import gcd, isqrt
from itertools import product


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def order_root(p, order):
    assert prime(p) and (p - 1) % order == 0
    for z in range(2, p):
        if pow(z, order, p) == 1 and all(pow(z, j, p) != 1 for j in range(1, order)):
            return z
    raise AssertionError("no root")


def real_pairs(z, d, p):
    # One inverse-pair of primitive roots per real coordinate.
    return [(pow(z, j, p), pow(z, -j, p)) for j in range(1, (d + 1) // 2) if gcd(j, d) == 1]


def values(n, p, d, e):
    from math import lcm
    m = lcm(d, e)
    z = order_root(p, m)
    if p > n:
        # F_n itself (L is a unit).
        coeff = [1] + [pow(j, -1, p) for j in range(1, n + 1)]
        exponent = 1
    else:
        # p^h F_n modulo p: H_floor(n/p^h)(X^p^h). The remaining
        # scalar L/p^h is a unit, irrelevant to zero/equality tests.
        exponent = 1
        while exponent * p <= n:
            exponent *= p
        coeff = [0] + [pow(j, -1, p) for j in range(1, n // exponent + 1)]
    def evaluate(x):
        x = pow(x, exponent, p)
        v = 0
        for c in reversed(coeff):
            v = (v * x + c) % p
        return v
    def group(d):
        return [tuple(map(evaluate, pair)) for pair in real_pairs(pow(z, m // d, p), d, p)]
    return group(d), group(e)


def row(n, p, d, e):
    assert n % d == n % e == 0 and d != e and gcd(p, n) == 1
    D, E = values(n, p, d, e)
    complex_pairs = real_pairs_count = coupled_pairs = actual_pairs = 0
    for (a, ai), (b, bi) in product(D, E):
        c = sum(x == y for x, y in product((a, ai), (b, bi)))
        r = a * ai % p == b * bi % p
        actual = a * ai % p == b * bi % p == 0
        complex_pairs += c
        real_pairs_count += r
        coupled_pairs += bool(c and r)
        actual_pairs += actual
        assert not actual or (c and r)
        # Exact support decomposition: shared zero or equal nonzero quadratic.
        assert bool(c and r) == (actual or (r and (a + ai - b - bi) % p == 0))
    return complex_pairs, real_pairs_count, coupled_pairs, actual_pairs


def main():
    # Strict false positives of the old rational gcd; all n are hard odd squares.
    strict = [(441,883,7,441), (441,883,21,49), (441,883,49,441),
              (441,883,63,147), (441,883,63,441), (441,883,147,441),
              (441,2647,21,147), (441,2647,49,441),
              (841,10093,29,841), (841,33641,29,841)]
    for n,p,d,e in strict:
        k = n.bit_length()-1
        assert 6*2**k <= 4*n < 7*2**k
        c,r,j,a = row(n,p,d,e)
        assert c > 0 and r > 0 and j == a == 0
        print(n,p,d,e,c,r,j,a)
    # Actual simultaneous singularity, #256 (not a new witness).
    n,p,d,e = 3579**2,19,3,9
    c,r,j,a = row(n,p,d,e)
    assert a > 0 and j >= a
    print(n,p,d,e,c,r,j,a)
    # Exhaustive integer valuation inequality for each real-pair group.
    for a,ai,b,bi in product(range(8), repeat=4):
        assert sum(min(x,y) for x,y in product((a,ai),(b,bi))) >= min(a+ai,b+bi)
    # Exact quadratic resultant identity and local excess formula (no floating point).
    def vp(x, p):
        assert x
        x = abs(x)
        k = 0
        while x % p == 0:
            k += 1
            x //= p
        return k
    count = 0
    for a,ai,b,bi in product(range(1,9), repeat=4):
        x, y = a*ai, b*bi
        S, T = a+ai, b+bi
        C = (a-b)*(a-bi)*(ai-b)*(ai-bi)
        h, t = y-x, S-T
        assert C == h*h + h*t*S + t*t*x
        if not (x and y and h and t and C):
            continue
        for p in (2,3,5,7):
            v = min(vp(C,p), vp(h,p))
            base = min(vp(x,p), vp(y,p))
            assert v == min(vp(h,p), vp(x,p)+2*vp(t,p))
            assert base <= v <= base+2*vp(t,p)
            if vp(t,p) == 0 or vp(x,p) != vp(y,p):
                assert v == base
            count += 1
    print('PASS: 10 strict controls, 1 actual collision, 4096 valuation inequalities,', count, 'exact local excess checks')

if __name__ == '__main__':
    main()
