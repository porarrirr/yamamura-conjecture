"""Integer and polynomial checks for the q = 7*2^92+1 example.

Run with CPython 3.12, no external packages. A surviving Fermat test
is never treated as a primality certificate.
"""

Q = 7 * 2**92 + 1
D = Q**2


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def monic(a, p):
    u = pow(a[-1], -1, p)
    return [x*u % p for x in a]


def rem(a, f, p):
    """Polynomial remainder; f must be monic. Low coefficient first."""
    a = a[:]
    assert f[-1] == 1
    for i in range(len(a) - len(f), -1, -1):
        c = a.pop() % p
        if c:
            for k in range(len(f)-1):
                a[i+k] -= c*f[k]
    return trim([x % p for x in a])


def square_mod(a, f, p):
    if not a:
        return []
    # Pack without any carries between coefficients.
    width = (2*p.bit_length() + len(a).bit_length() + 7) // 8
    data = b"".join(x.to_bytes(width, "little") for x in a)
    square = (int.from_bytes(data, "little")**2).to_bytes((2*len(a)-1)*width, "little")
    coeffs = [int.from_bytes(square[i:i+width], "little")
              for i in range(0, len(square), width)]
    return rem(coeffs, f, p)


def coprime(j, p):
    """gcd(H_j/X, X^D-1) = 1. A prime p has all the required inverses."""
    f = monic([pow(i, -1, p) for i in range(1, j+1)], p)
    a = [1]
    for bit in bin(D)[2:]:
        a = square_mod(a, f, p)
        if bit == "1":
            a = rem([0]+a, f, p)
    if not a:
        a = [0]
    a[0] = (a[0] - 1) % p
    trim(a)
    while a:
        a = monic(a, p)
        f, a = a, rem(f, a, p)
    return f == [1]


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    # Lucas criterion, with the complete factorization of Q-1.
    assert pow(3, Q-1, Q) == 1
    for r in (2, 7):
        assert pow(3, (Q-1)//r, Q) != 1
    assert Q % 3 == 2 and Q > 2
    z = pow(2, Q*(Q-1)//7, D)
    residues = [pow(z, i, D) for i in range(7)]
    assert len(set(residues)) == 7 and all(pow(x, 7, D) == 1 for x in residues)
    assert [x % 6 for x in residues] == [1, 0, 3, 0, 2, 2, 0]
    print("q", Q, "q^2", D)
    print("strict lower bound 47*q^2", 47*D)
    # Test reduction and repeated squaring against direct convolution.
    for p in (11, 101):
        for j in (2, 4, 7):
            f = [3] * j + [1]
            a = [p-i-1 for i in range(j)]
            raw = [0]*(2*j-1)
            for i, u in enumerate(a):
                for k, v in enumerate(a):
                    raw[i+k] += u*v
            assert square_mod(a, f, p) == rem(raw, f, p)
    for a in range(5):
        b = 3**a
        n = b*b*D
        assert 2*3**(119+2*a) <= n < 3**(120+2*a)
        assert b*b < Q and sum(pow(i, -1, Q) for i in range(1, b*b+1)) % Q
        assert (Q-1)//2 >= b
        if b > 1:
            h = next(h for h in range(1, 100) if 2*(h*b*b+1) <= 2**h)
            k = h*b*b + 1
            assert Q > 2*h*k and Q*b*b > h*(6*k*k-4*k)
        limit = max(n, 47*D)
        assert (47*D)**2 > n
        tested = fermat = small = polys = 0
        for k in range(limit//D):
            for i, u in enumerate(residues):
                p = k*D+u
                if p % 6 != 5:
                    continue
                tested += 1
                if pow(2, p-1, p) != 1:
                    fermat += 1
                    continue
                assert 47*D < p <= n
                j = n//p
                if j <= (1 if i == 0 else 7):
                    small += 1
                    continue
                assert coprime(j, p), (a, k, i, j)
                polys += 1
        assert tested == fermat+small+polys
        print(a, "binary", bin(n)[2:5], "candidates", tested, "Fermat exclusions", fermat,
              "short rows", small, "polynomial gcds", polys)
    # Ordinary second-band witnesses already exist at the two 110 inputs.
    for b, p, e in [(1, 151, 26), (3, 97, 29)]:
        n = b*b*D
        assert bin(n).startswith("0b110") and n//p**e == 2
        assert all(p % i for i in range(2, 13))
        assert pow(3*(pow(2, n, p)+1), (p-1)//2, p) == p-1


if __name__ == "__main__":
    main()
