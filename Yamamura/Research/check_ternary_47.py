"""Exact arithmetic for the 47 times powers of three family. CPython 3.12."""

from math import isqrt, lcm


def cube(n):
    # Direct evaluation at the two primitive cube roots modulo 169.
    L = lcm(*range(1, n + 1))
    c = L // 169
    assert c % 13 and 3*169 <= n < 40*13 and n % 3 == 0 and n % 13
    values = []
    for x in (22, 146):
        assert (x*x + x + 1) % 169 == 0
        y = (L + sum((L // i) * pow(x, i, 169) for i in range(1, n + 1))) % 169
        assert (6*y - c*(6*x + 3*x*x + 2*x**3)) % 169 == 0
        values.append(y)
    value = values[0] * values[1] % 169
    assert value % 13 == 0 and value != 0
    return value


def band(n, p):
    q = p
    while q*p <= n:
        q *= p
    return 2*q <= n < 3*q


def main():
    assert 25*200**2048 < 201**2048
    assert 3*729*201 < 2209*200 and 13*2209*201 < 40*729*200
    assert (6*22 + 3*22**2 + 2*22**3) % 169 == 65
    assert all((x + 7*x*x + 9*x**3 - 9*x*(x - 9)**2) % 13 == 0 for x in range(13))
    assert sum(pow(9, j, 13)*pow(j, -1, 13) for j in range(1, 40) if j % 13) % 13 == 0
    print("R3 mod 169", [(n, cube(n)) for n in range(507, 520, 3) if n % 13])
    a = 3087
    n = 2209 * 9**a
    M = 2**9796
    assert 3*M < 2*n and 4*n < 7*M
    assert 3 * 13**2647 < n and n < 40 * 13**2646
    primes = [p for p in range(5, 500) if all(p % j for j in range(2, isqrt(p) + 1))]
    hits = [p for p in primes if band(n, p)]
    assert hits[0] == 107
    first = next(p for p in hits if pow(3*(1 + pow(2, n, p)), (p-1)//2, p) == p-1)
    print("first band entry and first nonsquare", hits[0], first)


if __name__ == "__main__":
    main()
