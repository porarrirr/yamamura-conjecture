"""Exact full-digit rational-character replay; --flint adds a direct resultant."""
import sys
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def direct(p, q):
    from flint import nmod_poly
    # L_p = X P. The monomial has norm 1 on either primitive coset.
    P = nmod_poly([pow(i, -1, p) for i in range(1, p)], p)
    assert P.degree() == p - 2

    def geom(x, t):
        if t == 1:
            return x, nmod_poly([1], p)
        z, v = geom(x, t // 2)
        y, w = z * z % P, v * (1 + z) % P
        return (x * y % P, (w + y) % P) if t % 2 else (y, w)

    x = nmod_poly([0, 1], p)
    for j in (1, 2):
        x, phi = geom(x, q)
        # Restore the lost leading-degree factor after reducing Phi modulo P.
        deg = (q - 1) * q ** (j - 1)
        assert phi != 0
        v = int(P.resultant(phi)) * pow(int(P.leading_coefficient()), deg - phi.degree(), p) % p
        assert pow(v, (p - 1) // 2, p) == p - 1
        print('j', j, 'scalar-stripped resultant mod p', v)


def main():
    q, p = 58490881, 1279
    n = q*q
    M = 1 << (n.bit_length() - 1)
    assert prime(q) and prime(p) and q > 50000000
    assert 6 * M < 4 * n < 7 * M
    assert (p - 1) * p**4 <= n < p**5
    assert pow(q, (p - 1) // 2, p) == p - 1
    assert q % 2048 == 1 and 2048 > p
    assert pow(p, (q - 1) // 2, q) == q - 1
    assert pow(p, q - 1, n) == 649714717458047 != 1
    # Independent direct order cut: no exponent through deg P has p^e = 1 mod q.
    assert all(pow(p, e, q) != 1 for e in range(1, p - 1))
    print('q', q, 'p', p, 'n', n, 'M', M, 'digit', n // p**4)
    if '--flint' in sys.argv:
        direct(p, q)


if __name__ == '__main__':
    main()
