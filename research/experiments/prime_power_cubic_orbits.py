"""Independent exact checks for the active cubic bands at 13, 29, 37 and 41.

Run python3 research/experiments/prime_power_cubic_orbits.py with Python 3.
Checks are arithmetic only; the Lean endpoint establishes the actual
discriminant and Galois group implications.
"""

import eleven_hensel_orbits as arithmetic

CASES = (
    (13, 549, (7693, 14159, 20934), 1281, 5, 20),
    (29, 6097, (456181, 342956, 408121), 7627347, 9, 45),
    (37, 12663, (424749, 1696526, 738191), 645813, 7, 38),
    (41, 8615, (1398484, 1638649, 918650), 921805, 7, 39),
)


def check():
    for p, order, descending_tail, s, e, k in CASES:
        arithmetic.P = p
        tail = list(reversed(descending_tail))
        modulus = p**2
        one, x = [1, 0, 0], [0, 1, 0]
        assert arithmetic.powers_and_sum(order, tail, p**4) == (one, [0] * 3)
        assert arithmetic.powers_and_sum(p**3, tail, modulus)[0] == x
        band = [4 * pow(j, -1, p) % p for j in range(1, 4)]
        assert [u % p for u in tail] == band
        for a in range(3):
            w = arithmetic.powers_and_sum(p**a, tail, modulus)[0]
            for first in (0, 1):
                v, r = one, [p * first, 0, 0]
                for j in range(1, 5 * p):
                    v = arithmetic.mul(v, w, tail, modulus)
                    c = (pow(j // p, -1, modulus) if j % p == 0
                         else p * pow(j, -1, modulus))
                    r = [(u + c * q) % modulus for u, q in zip(r, v)]
                    if j >= 4 * p:
                        assert all(u % p == 0 for u in r)
                        assert arithmetic.coprime(band + [1], [u // p for u in r])
        n = s**2
        assert s % 2 and s % p and n % order == 0
        assert 4 * p**e <= n < 5 * p**e
        assert 6 * 2**k <= 4 * n < 7 * 2**k
        print(f"p={p}: {6*p} checked cells; third-quartile n={n}")


if __name__ == "__main__":
    check()
