"""Exact low-order norm / complementary resultant certificates (Python 3, SymPy)."""
from math import gcd, lcm, isqrt
from time import perf_counter
from sympy import Poly, cyclotomic_poly, Symbol, ZZ, isprime
from sympy.polys.densearith import dup_rem
from sympy.polys.euclidtools import dup_resultant

x = Symbol("x")


def strip(m, a):
    """Remove the entire prime support of a, not just gcd(m,a)."""
    while (g := gcd(m, a)) > 1:
        m //= g
    return m


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def euclid(a, b, m):
    """Only divide by units in Z/mZ; success certifies a Bezout identity."""
    assert m > 1
    a = trim([z % m for z in a])
    b = trim([z % m for z in b])
    steps = 0
    while b:
        g = gcd(b[-1], m)
        if g != 1:
            return "nonunit", g, steps
        if len(b) == 1:
            return "coprime", 1, steps
        inv = pow(b[-1], -1, m)
        b = [z * inv % m for z in b]
        for j in range(len(a) - len(b), -1, -1):
            c = a[j + len(b) - 1]
            if c:
                for k in range(len(b) - 1):
                    a[j + k] = (a[j + k] - c * b[k]) % m
                a[j + len(b) - 1] = 0
        a, b = b, trim(a)
        steps += 1
    return "shared", 1, steps


def data(n, d):
    assert n % 2 == 1 and d > 1 and n % d == 0
    L = lcm(*range(1, n + 1))
    A = [L] + [L // k for k in range(1, n + 1)]
    phi = [int(v) for v in Poly(cyclotomic_poly(d, x), x).all_coeffs()]
    N = int(dup_resultant(phi, dup_rem(A[::-1], phi, ZZ), ZZ))
    assert N > 0
    C = [int(v) for v in Poly.from_list([1] * n, x).exquo(
        Poly.from_list(phi, x)).all_coeffs()][::-1]
    return L, A, N, C


def attempt(n, d):
    L, A, N, C = data(n, d)
    m = strip(N, L)
    removed = []
    steps = 0
    while m > 1 and isqrt(m)**2 != m:
        outcome, g, k = euclid(A, C, m)
        steps += k
        if outcome in ("coprime", "shared"):
            return N, m, outcome, removed, steps
        removed.append(g)
        m = strip(m, g)
    return N, m, "square-or-empty", removed, steps


def main():
    import sys
    if len(sys.argv) > 1:
        for arg in sys.argv[1:]:
            n, d = map(int, arg.split(","))
            t = perf_counter()
            N, M, outcome, removed, steps = attempt(n, d)
            print(n, d, N.bit_length(), M.bit_length(), N % 8, M % 8,
                  outcome, removed, steps, perf_counter() - t, flush=True)
        return
    for n, d, quotient, bits, steps in [(25, 5, 11, 134, 20),
                                       (49, 7, 1, 427, 42),
                                       (441, 3, 103, 1263, 438)]:
        N, M, outcome, removed, count = attempt(n, d)
        assert n // (1 << (n.bit_length() - 3)) == 6
        assert outcome == "coprime" and not removed and count == steps
        assert N == M * quotient and gcd(M, quotient) == 1
        assert M.bit_length() == bits and isqrt(M)**2 < M
        print("private-support certificate", n, d, bits, M % 8, count)
    n, d, p = 841, 29, 9281
    L, A, N, C = data(n, d)
    assert n // (1 << (n.bit_length() - 3)) == 6
    assert p > n and isprime(p) and gcd(N, p*p) == p
    assert N % (p*p) == 30970697
    assert euclid(A, C, p) == ("coprime", 1, 812)
    print("private prime certificate", n, d, p)
    for n in (3249, 6561):
        L, A, N, C = data(n, 3)
        assert n // (1 << (n.bit_length() - 3)) == 6
        assert gcd(N, L) == 1 and N % 8 == 5
        print("nonsquare lower norm only (not a certificate)", n, N.bit_length())


if __name__ == "__main__":
    main()
