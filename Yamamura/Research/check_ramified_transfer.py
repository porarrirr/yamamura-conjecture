"""Replay a Proth certificate and a degree-289 harmonic resultant.

The large degree enters only through integer inequalities and modular powers.
The Euclidean resultant uses ascending coefficient lists, without padding.
"""

from hashlib import sha256
from math import isqrt, lcm


def check(ok):
    if not ok:
        raise ArithmeticError("failed ramified test")


def band(n, primes):
    tests = []
    for r in primes:
        z = r
        while z * r <= n:
            z *= r
        if 2 * z <= n < 3 * z:
            tests.append(r)
    return tests


def resultant(f, g, p):
    out = 1
    while len(g) > 1:
        n, m = len(f) - 1, len(g) - 1
        rem = f.copy()
        inv = pow(g[-1], -1, p)
        while len(rem) >= len(g):
            t = rem.pop() * inv % p
            for i in range(1, m + 1):
                rem[-i] = (rem[-i] - t * g[-i - 1]) % p
        while rem and not rem[-1]:
            rem.pop()
        if not rem:
            return 0
        # Res(f,g) = (-1)^(nm) lc(g)^(n-deg(rem)) Res(g,rem).
        out = out * (-1 if n * m % 2 else 1) * pow(g[-1], n - len(rem) + 1, p) % p
        f, g = g, rem
    return out * pow(g[0], len(f) - 1, p) % p


def harmonic(d, q):
    denominator = lcm(*range(1, d + 1))
    h = [0] + [(denominator // i) % q for i in range(1, d + 1)]
    check(h[-1] != 0)
    return sum(h) % q, resultant([1] * d, h, q)


def run():
    # Controls with a shared root, a degree drop, and a split linear factor.
    check(resultant([1, 1], [2, 2], 5) == 0)
    check(resultant([2, 0, 1], [3, 0, 2], 7) == 1)
    check(resultant([2, 1], [3, 1], 7) == 1)
    # At 163 the monic polynomial H_9/(X*lc(H_9)) has norm 154 (#291).
    check(harmonic(9, 163)[1] == 154 * pow(2520 // 9, 8, 163) % 163)
    primes = [r for r in range(5, 10001) if all(r % i for i in range(2, isqrt(r) + 1))]
    u, k, r = 17, 2515, 1 << 640
    target = 13 << (k - 1)
    active = band(target, primes)
    period = lcm(*(p - 1 for p in active))
    odd = period // (period & -period)
    residue = (pow(u, -1, odd) - 1) * pow(r, -1, odd) % odd
    lo = isqrt(target) // (u * r)
    a = lo + (residue - lo) % odd
    if a % 2 == 0:
        a += odd
    a += 2 * odd * 102
    q = a * r + 1
    # A prime divisor of q must be 1 mod 2^640 by the order of 3.
    check(0 < a < r and a % 2 == 1 and pow(3, (q - 1) // 2, q) == q - 1)
    n = (u * q) ** 2
    check(6 << k < n < 7 << k and u * u < q)
    check(len(active) == 59 and band(n, primes) == active and n % period == 1)
    for p in active:
        check((3 * (pow(2, n, p) + 1) - 9) % p == 0)
    # Locate the first ordinary detector beyond the cutoff as a scope check.
    later = [p for p in range(10001, 10710) if all(p % i for i in range(2, isqrt(p) + 1))]
    hits = [p for p in band(n, later)
            if pow(3 * (pow(2, n, p) + 1), (p - 1) // 2, p) == p - 1]
    check(hits == [10709] and 2 * 10709**188 <= n < 3 * 10709**188)
    print("first second-band detector = 10709 at exponent 188")
    value, norm = harmonic(u * u, q)
    check(value != 0 and pow(norm, (q - 1) // 2, q) == q - 1)
    print(f"prime bits={q.bit_length()} root bits={(u*q).bit_length()} degree bits={n.bit_length()}")
    print(f"primes in [5,10000]={len(primes)} active={len(active)} all residues=9 mod p")
    print("ramified prime q =", q)
    print("sha256(decimal harmonic norm mod q) =", sha256(str(norm).encode()).hexdigest())


if __name__ == "__main__":
    run()
