"""Exact additive stationary support gates, for every p in 50 gap classes."""
from math import gcd, isqrt, lcm
from time import monotonic

from flint import fmpq_poly, fmpz_poly, nmod_poly


GAPS = {
    12: (67,), 16: (31,), 46: (3511,), 52: (103,),
    76: (151,), 86: (1531,), 88: (233,),
}


S3_GAPS = {
    (12,1):(23,), (12,2):(89,), (34,1):(43,), (46,2):(181,271),
    (52,1):(613,), (52,2):(137,1021), (64,2):(127,),
    (78,2):(89,), (82,2):(109,), (84,2):(167,), (98,2):(389,),
}


def harmonic(n, p):
    return nmod_poly([1]+[pow(j, -1, p) for j in range(1, n+1)], p)


def gates(g):
    v = fmpz_poly([0, 1])
    s = [fmpz_poly([2]), fmpz_poly([1])]
    u = [fmpz_poly(), fmpz_poly([1])]
    for _ in range(2, g+1):
        s.append(s[-1]-v*s[-2])
        u.append(u[-1]-v*u[-2])
    d = lcm(*range(1, g))
    q = (s[g]-1)//v
    r = sum((d//(g-j))*u[j] for j in range(1, g))
    if g >= 4:
        m = g//2
        reduced = d*q+2*r
        assert reduced.degree() == m-2
        assert int(reduced[m-2]) == (-1)**(m-1)*(d//3)
    inv = d*u[g]+sum((d//j)*u[j] for j in range(1,g))
    a, c = d*(1+u[g]-v*u[g-1]), -d*u[g]
    for j in range(1,g):
        a += (d//j)*u[j] - (d//j+d//(g-j))*v*u[j-1]
        c += (d//(g-j)-d//j)*u[j]
    mixed = a*a+a*c+v*c*c
    return q, r, d, inv, mixed


def from_int(poly, p):
    return nmod_poly([int(c) % p for c in poly], p)


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))


def possible_primes(g, q, stationary_gates):
    v = fmpz_poly([0, 1])
    second = int(q.resultant(q(v**g)))
    assert second
    out, sizes = [], []
    for k, gate in enumerate(stationary_gates):
        first = int(q.resultant(gate))
        assert first
        sizes.append(abs(first).bit_length())
        shared = gcd(first, second)
        candidates = GAPS.get(g, ()) if k == 0 else S3_GAPS.get((g,k), ())
        for p in range(2, g+1):
            while shared % p == 0:
                shared //= p
        for p in candidates:
            assert p > g and prime(p) and shared % p == 0
            out.append((k,p))
            while shared % p == 0:
                shared //= p
        assert shared == 1, (g, k, shared)
    return out, max(sizes)


def supports(n, p, q, r):
    g = p-n
    x = nmod_poly([0, 1], p)
    q, r = from_int(q, p), from_int(r, p)
    synced = q.gcd(r)
    if synced.degree() > 0:
        synced = synced.gcd(q(x.pow_mod(g, synced)))
    product_gate = synced(x*(1-x))
    torsion = nmod_poly([1]*n, p)
    explicit = harmonic(n, p)
    actual = torsion.gcd(explicit)
    literal_both = actual.gcd(actual(1-x)).gcd(torsion(1-x))
    # Ignore x=y: a single stationary point is not a pair.
    if literal_both.gcd(2*x-1).degree():
        literal_both //= literal_both.gcd(2*x-1)
    by_gate = product_gate.gcd(torsion).gcd(torsion(1-x)).gcd(explicit)
    if by_gate.gcd(2*x-1).degree():
        by_gate //= by_gate.gcd(2*x-1)
    assert by_gate == literal_both
    return synced.degree(), actual.degree(), literal_both.degree()


def inverted_support(g, k, p):
    n = p-g
    x = nmod_poly([0,1],p)
    y = 1-x
    s = nmod_poly([1]*n,p)
    stationary = s.gcd(harmonic(n,p))
    inv = nmod_poly(list(reversed(list(stationary))),p)
    start = inv if k == 1 else stationary
    pairs = start.gcd(inv(y)).gcd(s).gcd(s(y))
    diagonal = 2*x-1 if k == 1 else x*y-1
    pairs //= pairs.gcd(diagonal)
    assert pairs.degree() == 0
    return stationary.degree()


def rational_dynamics(g, q):
    """Independent bounded-degree iterates; no expanded monomial X^(g^m)."""
    q = fmpq_poly(q)
    if q.degree() == 0:
        return 0
    v = fmpq_poly([0, 1])
    u, h = v, q
    for i in range(1, q.degree()+1):
        u = (u**g) % q
        h = h.gcd(q(u))
        if h.degree() == 0:
            return i
    raise AssertionError((g,h))


def actual_torsion_controls():
    for n, p, x, y, first, second, unit in (
        (25, 101, 5, 97, 14, 92, 3),
        (49, 197, 16, 182, 173, 87, 74),
        (1681, 1723, 262, 1462, 1517, 854, 451),
    ):
        g = p-n
        q, r, d, inv, mixed = gates(g)
        c = (x*y) % p
        assert (x+y)%p == 1 and x != y
        assert pow(x,n,p) == pow(y,n,p) == 1
        assert from_int(q,p)(c) == 0
        f = harmonic(n,p)
        assert f(x) == first and f(y) == second
        assert (first-second-(x-y)*int(from_int(r,p)(c))*pow(d,-1,p))%p == 0
        # Independent inverse and mixed reflection relations.
        scale = pow(d,-1,p)
        a, b = f(pow(x,-1,p)), f(pow(y,-1,p))
        gx, gy = pow(x,g,p), pow(y,g,p)
        assert (gx*int(a)-gy*int(b)-scale*(x-y)*int(from_int(inv,p)(c)))%p == 0
        weighted = (int(f(x))+gy*int(b))*(int(f(y))+gx*int(a))
        assert (weighted-scale**2*int(from_int(mixed,p)(c)))%p == 0
        full = nmod_poly([1]*n,p)
        assert int(full.resultant(f)) == unit
        assert pow(unit,(p-1)//2,p) == (1 if p==1723 else p-1)


def main():
    t = monotonic()
    rows, other, bits, iterations = [], [], 0, 0
    for g in range(2, 101, 2):
        q, r, _, inv, mixed = gates(g)
        primes, k = possible_primes(g, q, (r,inv,mixed))
        bits = max(bits,k)
        if g <= 32:
            iterations += rational_dynamics(g,q)
        for mode, p in primes:
            if mode:
                other.append((g,mode,p,inverted_support(g,mode,p)))
                continue
            row = supports(p-g,p,q,r)
            rows.append((g,p,*row))
            assert row[-1] == 0
    assert rows == [
        (12, 67, 1, 0, 0), (16, 31, 1, 0, 0),
        (46, 3511, 1, 0, 0), (52, 103, 1, 0, 0),
        (76, 151, 1, 1, 0), (86, 1531, 0, 0, 0),
        (88, 233, 1, 1, 0),
    ]
    assert len(other) == 13
    actual_torsion_controls()
    print(f"50 complete gap classes, largest resultant {bits} bits, "
          f"{iterations} rational iterate gcds, candidates {rows}; "
          f"13 inverse/mixed candidates {other}; three actual torsion/angle controls; PASS {monotonic()-t:.2f}s")


if __name__ == "__main__":
    main()
