"""Exact controls for harmonic-lattice-equivalence.md, standard library only."""
from fractions import Fraction
from math import comb, gcd, isqrt, lcm
from platform import python_version


def value(f, z, m):
    y = 0
    for a in reversed(f):
        y = (y*z+a) % m
    return y


def shift(v, phi):
    return [a-v[-1]*b for a, b in zip([0]+v[:-1], phi)]


def inverse(f, phi):
    """Return minimal denominator, integral numerator in the power basis."""
    d = len(phi)-1
    c = [0]*d
    for a in reversed(f):
        c = shift(c, phi)
        c[0] += a
    cols = [c]
    for _ in range(1, d):
        cols.append(shift(cols[-1], phi))
    rows = [list(map(Fraction, row)) + [Fraction(i == 0)]
            for i, row in enumerate(zip(*cols))]
    for j in range(d):
        k = next(i for i in range(j, d) if rows[i][j])
        rows[j], rows[k] = rows[k], rows[j]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in range(d):
            if j != i:
                rows[i] = [a-rows[i][j]*b for a, b in zip(rows[i], rows[j])]
    e = lcm(*(row[-1].denominator for row in rows))
    v = [int(row[-1]*e) for row in rows]
    assert [sum(a*b for a, b in zip(v, row)) for row in zip(*cols)] == [e]+[0]*(d-1)
    assert gcd(*v, e) == 1
    return e, v


def supported(x, y):
    z = x
    while (g := gcd(z, y)) != 1:
        z //= g
    return x//z


def extract(q, f):
    n, d = q*q, q*(q-1)
    phi = [int(i % q == 0) for i in range(d+1)]
    e, v = inverse(f, phi)
    b, _ = inverse(f, [1]*q)
    w = shift(v, phi)
    delta = gcd(e, *(v[i]*w[j]-v[j]*w[i] for i in range(d) for j in range(i)))
    h = gcd(delta, e//gcd(e, b))
    h //= supported(h, lcm(*range(1, n+1)))
    j = supported(h, e//h)
    mixed = supported(h, b)
    assert j % mixed == 0
    m = supported(e, h)
    if h > 1:
        # Solve w = r v modulo h by combining one coordinate at a time.
        r, modulus = 0, 1
        for x, y in zip(v, w):
            g = gcd(modulus*x, h)
            assert (y-r*x) % g == 0
            r += modulus*((y-r*x)//g * pow(modulus*x//g, -1, h//g) % (h//g))
            modulus *= h//g
        assert modulus == h and value(phi, r, h) == 0
        while modulus != m:
            modulus = gcd(modulus**2, m)
            r = (r - value(phi, r, modulus) *
                 pow(value([i*x for i, x in enumerate(phi)][1:], r, modulus), -1, modulus)) % modulus
        assert value(phi, r, m) == value(f, r, m) == 0
    else:
        r = 0
    return (e, b, delta, h, j, mixed, m), r


def ordp(a, p):
    assert a
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def check(q, p, f, result, roots, mod):
    integers, r = result
    depths = [ordp(value(f, z, mod), p) for z in roots]
    upper = sorted((a, z) for i, (a, z) in enumerate(zip(depths, roots), 1) if i % q)
    a, y = upper[-1]
    c = upper[-2][0]
    b = max(depths[q-1::q])
    g = max(0, a-max(b, c))
    expected = [a, b, a-c, g, g if max(c, b) else 0, g if b else 0, a if g else 0]
    assert [ordp(x, p) for x in integers] == expected
    if g:
        assert (r-y) % p**a == 0
    # Coefficients of A(z - t A(z)/p^k)/A(z) for an individual upper site.
    for i, (depth, z) in enumerate(zip(depths, roots), 1):
        if i % q == 0 or depth == 0:
            continue
        k = depth//2
        assert value([j*x for j, x in enumerate(f)][1:], z, mod) == 0
        for j in range(2, len(f)):
            coeff = value([comb(l, j)*f[l] for l in range(j, len(f))], z, mod)
            order = (ordp(coeff, p) if coeff else 10) + (j-1)*depth
            assert order >= j*k
            if j == 2:
                assert order == depth < j*(k+1)
    return a, c, b


def main():
    print("Python", python_version())
    for q in (3, 5, 7):
        n = q*q
        L = lcm(*range(1, n+1))
        f = [L]+[L//i for i in range(1, n+1)]
        result = extract(q, f)
        found, trials, contacts = set(), 0, 0
        print("q", q, "J product, mixed product", result[0][4:6])
        for p in range(2*n+1, 20000, 2*n):
            if any(p % k == 0 for k in range(2, isqrt(p)+1)):
                continue
            z = next(y for i in range(2, p) if pow((y := pow(i, (p-1)//n, p)), q, p) != 1)
            mod = p**10
            z = pow(z, p**9, mod)
            roots = [pow(z, i, mod) for i in range(1, n)]
            assert pow(z, n, mod) == 1 and len(set(y % p for y in roots)) == n-1
            a, c, b = check(q, p, f, result, roots, mod)
            trials += 1
            contacts += int(a > 0)
            if q == 7 or len(found) == 9:
                continue
            values = [value(f, u, p) for u in roots]
            for i, y in enumerate(roots, 1):
                if i % q == 0:
                    continue
                others = [j for j, u in enumerate(values, 1) if i != j and values[i-1] == u]
                kind = ("mixed" if any(j % q == 0 for j in others)
                        else "multiple" if others else "isolated")
                for depth in (1, 4, 5):
                    if (kind, depth) in found:
                        continue
                    t = (p**depth-value(f, y, mod))*pow(L, -1, mod) % mod
                    shifted = [L*(1+t)]+f[1:]
                    triple = check(q, p, shifted, extract(q, shifted), roots, mod)
                    assert ordp(value(shifted, y, mod), p) == depth
                    print(kind, q, p, i, depth, triple)
                    found.add((kind, depth))
        print("actual tests, upper contacts", trials, contacts)
        assert len(found) == {3: 6, 5: 9, 7: 0}[q]


if __name__ == "__main__":
    main()
