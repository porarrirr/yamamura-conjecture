"""Independent integer check of ElevenHenselOrbitTables, Python 3 stdlib only.

Lists in the evaluator are in ascending order. Monic high-precision tails
are transcribed in descending order, as in ElevenHenselOrbitCertificates.
Run from the repository root with python3 research/experiments/eleven_hensel_orbits.py.
"""

from itertools import product

P = 11
ORBITS = (
    (6, 80525, [1119733, 1416939, 640257, 1481527, 378703]),
    (8, 9743585, [160118385, 128928739, 155847643, 138140411, 129700614,
                  210552489, 39732888]),
)


def mul(a, b, tail, modulus):
    d = len(tail)
    z = [0] * (2 * d - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i + j] = (z[i + j] + x * y) % modulus
    for i in range(len(z) - 1, d - 1, -1):
        for j, coeff in enumerate(tail):
            z[i - d + j] = (z[i - d + j] - z[i] * coeff) % modulus
    return z[:d]


def powers_and_sum(n, tail, modulus):
    d = len(tail)
    x = [0, 1] + [0] * (d - 2)
    power = [1] + [0] * (d - 1)
    geom = [0] * d
    for bit in bin(n)[2:]:
        geom = [(u + v) % modulus
                for u, v in zip(geom, mul(power, geom, tail, modulus))]
        power = mul(power, power, tail, modulus)
        if bit == "1":
            geom = [(u + v) % modulus for u, v in zip(geom, power)]
            power = mul(power, x, tail, modulus)
    return power, geom


def coprime(a, b):
    def trim(x):
        while x and x[-1] == 0:
            x.pop()
        return x

    a, b = trim(a.copy()), trim(b.copy())
    while b:
        inverse = pow(b[-1], -1, P)
        while len(a) >= len(b):
            offset = len(a) - len(b)
            factor = a[-1] * inverse
            for j, y in enumerate(b):
                a[j + offset] = (a[j + offset] - factor * y) % P
            trim(a)
        a, b = b, a
    return len(a) == 1


def check():
    for m, order, descending_tail in ORBITS:
        tail = descending_tail[::-1]
        d = len(tail)
        modulus = P ** (d + 1)
        x = [0, 1] + [0] * (d - 2)
        one = [1] + [0] * (d - 1)
        assert powers_and_sum(order, tail, modulus) == (one, [0] * d)
        assert powers_and_sum(P ** d, tail, P ** 2)[0] == x
        band = [(m * pow(j, -1, P)) % P for j in range(1, m)]
        assert [a % P for a in tail] == band
        for a, b, first in product(range(d), range(P), (False, True)):
            w = powers_and_sum(P ** a, tail, P ** 2)[0]
            v, r = one, [P * int(first)] + [0] * (d - 1)
            for j in range(1, P * m + b + 1):
                v = mul(v, w, tail, P ** 2)
                c = (pow(j // P, -1, P ** 2) if j % P == 0
                     else P * pow(j, -1, P ** 2))
                r = [(u + c * q) % (P ** 2) for u, q in zip(r, v)]
            assert all(u % P == 0 for u in r), (m, a, b, first, r)
            assert coprime(band + [1], [u // P for u in r]), (m, a, b, first, r)
        print(f"band {m}: degree {d}, exponent {order}, {2 * P * d} checked cells")


if __name__ == "__main__":
    check()
