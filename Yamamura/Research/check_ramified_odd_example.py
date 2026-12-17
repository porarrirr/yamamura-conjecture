"""A square of 69,630 bits. Run with assertions enabled and python-flint 0.9.0."""

from hashlib import sha256
from math import isqrt, log2

from flint import fmpz as Z, nmod_poly


def primes(bound):
    sieve = bytearray([1]) * (bound + 1)
    sieve[0:2] = bytes(2)
    for j in range(2, isqrt(bound) + 1):
        if sieve[j]:
            sieve[j*j::j] = bytes((bound - j*j)//j + 1)
    return sieve


def band_data(bound, sieve, H, delta, A):
    """Find all band-two bases and a modulus for the progression of roots."""
    lo, hi = H - delta, H + delta
    L = Z(2)
    band = []
    for q in range(5, bound + 1, 2):
        if not sieve[q]:
            continue
        # The approximation only selects a candidate. Check its entire
        # interval and both excluded boundaries by exact integer comparisons.
        e = int((H.bit_length() - 1) / log2(q))
        Q = Z(q)**e
        if H >= Q*q:
            Q *= q
            e += 1
        assert e >= 1 and Q <= lo and hi < q*Q
        assert abs(H - 2*Q) > delta and abs(H - 3*Q) > delta
        if 2*Q < H < 3*Q:
            t = (q-1) // A.gcd(q-1)
            assert t.gcd(A) == 1
            L = L.lcm(t)
            band.append((q, e))
    return L, band


def root(H, p, A, L):
    """m = A z, m = 1 mod L and z = 1 mod p, choosing the last m below sqrt(H)."""
    z = pow(A, -1, L)
    z += L * ((1-z) * pow(L, -1, p) % p)
    z += p*L * ((H.isqrt()//A - z) // (p*L))
    return A*z


def check_983():
    """Check the only nonzero odd-order root of H_6 and its second digit."""
    p = 983
    X = nmod_poly([0, 1], p)
    F = nmod_poly([0] + [pow(i, -1, p) for i in range(1, 7)], p)
    g = nmod_poly([962, 899, 682, 170, 1], p)
    assert F == 164*X*(X+421)*g
    assert pow(X, p**4, g) == X and g.gcd(pow(X, p*p, g)-X) == 1
    assert (p**4-1) % 64 == 32
    assert g.gcd(pow(X, (p**4-1)//32, g)-1) == 1
    assert pow(562, 491, p) == 1
    w = pow(562, p, p*p)
    h = sum(pow(w, j, p*p)*pow(j, -1, p*p) for j in range(1, 7)) % (p*p)
    assert h % p == 0
    assert (h//p + sum(pow(562, j, p)*pow(j, -1, p)
                       for j in range(1, 6*p) if j % p)) % p == 830


def main():
    Y, p, D = 1783163, 983, 491
    A, U = Z(p*D**2), Z(p)**7004
    H, delta = 6*U + U//2048, Z(1) << 69500
    lo, hi = H - delta, H + delta
    assert 6*Z(2)**69629 < 4*lo < 4*hi < 7*Z(2)**69629
    assert 6*U < lo < hi < 6*U + U//p
    sieve = primes(Y)
    assert sieve[D] and sieve[p]
    L, band = band_data(Y, sieve, H, delta, A)
    assert sum(sieve[5:]) == 133897 and len(band) == 4163
    m = root(H, p, A, L)
    n = m*m
    assert m > 0 and lo < n <= H and m % L == 1 and m % A == 0 and m % (p*p) != 0
    assert m.bit_length() == 34815 and n.bit_length() == 69630
    bad = [(q, e) for q, e in band
           if Z(3*(1 + pow(2, int(n % (q-1)), q))).jacobi(q) == -1]
    assert bad == [(Y, 3353)]
    check_983()
    digest = sha256(str(n).encode()).hexdigest()
    assert digest == "d25485fb05693648e01758ca96a1a18eb453760315e841537b3d69663113a0a0"
    print("bits(n), band size, first witness, SHA-256", n.bit_length(), len(band), bad[0], digest)


if __name__ == "__main__":
    main()
