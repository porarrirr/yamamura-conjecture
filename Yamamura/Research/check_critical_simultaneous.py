"""Dyadic sign rows and actual split-prime controls. Python 3 standard library."""
from math import gcd, isqrt, prod


def prime_powers(n):
    for p in range(3, isqrt(n)+1, 2):
        if n % p:
            continue
        t = 1
        while n % p == 0:
            n //= p
            t *= p
        yield p, t
    if n > 1:
        yield n, n


def check(n):
    m = 1 << (n.bit_length()-1)
    assert isqrt(n)**2 == n and 6*m <= 4*n < 7*m and n % 2
    factors = list(prime_powers(n))
    supports = []
    for p, t in factors:
        base = t // p
        s = {0, base}
        v = 1
        while v < base:
            s.update((v, v + base))
            v *= p
        supports.append((t, s))
    f = [int(all(i % t in s for t, s in supports)) for i in range(n)]
    signs = [f[i] ^ f[-i] for i in range(n)]
    for p, _ in factors:
        step = n // p
        assert all(sum(f[i::step]) % 2 == 0 for i in range(step))
    # Conjugate functionals on the power basis of the full dyadic algebra.
    phi = prod(t - t // p for p, t in factors)
    basis = {}
    for a in range(1, n):
        if gcd(a, n) != 1:
            continue
        row = sum(f[(a*i) % n] << i for i in range(phi))
        while row and row.bit_length() in basis:
            row ^= basis[row.bit_length()]
        assert row
        basis[row.bit_length()] = row
    assert len(basis) == phi
    counts = {}
    for i in range(1, n):
        d = n // gcd(i, n)
        counts[d] = counts.get(d, 0) + signs[i]
    assert all(c == 2**(1+sum(d % (p*p) == 0 for p, _ in factors))
               for d, c in counts.items())
    # Rank of the map sending a linear functional on the dyadic algebra
    # to all signs. Construct its transpose using a polynomial basis.
    cycl = 3  # X+1
    for p, t in factors:
        cycl = extend_cyclotomic(cycl, p, t)
    assert cycl.bit_length()-1 == phi
    xs = [1]
    for _ in range(1, n):
        y = xs[-1] << 1
        xs.append(y ^ cycl if y >> phi else y)
    rows = {}
    for i in range(1, n):
        z, b = xs[i] ^ xs[-i], signs[i]
        while z and z.bit_length() in rows:
            v, c = rows[z.bit_length()]
            z, b = z ^ v, b ^ c
        if z:
            rows[z.bit_length()] = z, b
        else:
            assert b == 0
    assert len(rows) == phi//2
    print(n, "dual", len(basis), "rank", len(rows), "counts", sorted(counts.items()), flush=True)
    if n != 25:
        return
    p = 236265751
    assert p % 8 == 7 and all(p % j for j in range(3, isqrt(p)+1, 2))
    w = pow(209465426, 7, p)
    assert pow(w, n, p) == 1 and pow(w, 5, p) != 1
    inv = [pow(j, -1, p) for j in range(1, n+1)]
    for i in range(1, n):
        z, u = pow(w, i, p), 0
        for c in reversed(inv):
            u = (u*z+c) % p
        assert pow(1+z*u, (p-1)//2, p) == (-1)**signs[i] % p
    print("  prime, root, negative exponents", p, w,
          [i for i in range(1,n) if signs[i]])


def extend_cyclotomic(f, p, t):
    # Phi_{mp^a}(X)=Phi_m(X^{p^a})/Phi_m(X^{p^{a-1}}), p not dividing m.
    def subst(k):
        return sum(1 << (i*k) for i in range(f.bit_length()) if f >> i & 1)
    r, b, q = subst(t), subst(t//p), 0
    while r:
        shift = r.bit_length() - b.bit_length()
        assert shift >= 0
        r ^= b << shift
        q ^= 1 << shift
    return q


if __name__ == '__main__':
    for n in (25, 49, 441, 3249):
        check(n)
