"""Finite controls for harmonic-secondary-depth.md, Python 3 standard library."""
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt, prod
import platform

from check_harmonic_repeated_depth import data, mul, plus, primitive_lift, value


def orbit_check(q):
    n = q*q
    for r in range(n//2+1):
        def perm(i):
            return i ^ 1 if i < 2*r else i

        def index(k):
            return sum(tuple(sorted(map(perm, a))) != a
                       for a in combinations(range(n), k)) // 2

        e, f, g = map(index, (1, 2, 3))
        c = (n-2)*e - f
        t = 3*comb(n-2, 2)*e - 3*g - (3*n-14)*c
        assert e == r and c == r*(r-1)
        h = e
        for i in range(1, n//2+1):
            following = min(e, max(c-(i-1)*e, 0))
            assert h-following == i*int(r == i)
            h = following
        assert h == 0
        assert max(f-(n-3)*e, 0) == int(r == 1)
        assert max(t, 0) == 4*int(r == 2)
        assert max(t+4*c-6*e, 0) == 6*int(r == 3)
    print("orbits", q, n//2+1)


def budget_check():
    count = 0
    for upper in combinations_with_replacement(range(7), 6):
        for lower in combinations_with_replacement(range(7), 3):
            r = sum(s % 2 for s in upper+lower)
            e = sum(s-s % 2 for s in upper+lower)
            h = max(upper[-2], lower[-1])
            j = max(upper[-1]-h, 0) if h else 0
            assert sum(upper[:-1])+j <= e+max(0, r-1) <= e+r*(r >= 2)-(r == 2)
            count += 1
    print("depth profiles", count)


def derivative(a):
    return [i*c for i, c in enumerate(a) if i]


def trim(a, p):
    a = [c % p for c in a]
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    a = trim(a, p)
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        a = trim(plus(a, [0]*(len(a)-len(b))+b, -a[-1]*inv), p)
    return a


def monic_gcd(a, b, p):
    a, b = trim(a, p), trim(b, p)
    while b:
        a, b = b, remainder(a, b, p)
    return [c*pow(a[-1], -1, p) % p for c in a]


def actual(q, p):
    a, _ = data(q)
    z = primitive_lift(q, p, 2)
    roots = [pow(z, i, p*p) for i in range(1, q*q)]
    hits = [x for x in roots if not value(a, x, p)]
    assert len(hits) == 1 and value(a, hits[0], p*p)
    assert pow(hits[0], q, p) != 1
    assert monic_gcd(a, derivative(a), p) == [(-hits[0]) % p, 1]
    print("actual", q, p, "one upper simple-depth contact")


def is_prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def build(q, order, count):
    a, _ = data(q)
    n, d = q*q, q*(q-1)
    band = [p for p in range(2, n+1) if is_prime(p)
            and any(n < 2*p**i <= 2*n for i in range(1, n.bit_length()+1))]
    base = [0]*q + mul([prod(band)]*q, [1]*q)
    t = 2*(order+1)
    lifts = []
    b, w = a, [1]
    p = n**4+n+1
    for step in range(count):
        while True:
            p += 2*n
            if not is_prime(p):
                continue
            y = primitive_lift(q, p, 2)
            roots = [pow(y, i, p*p) for i in range(1, n)]
            if all(value(w, x, p) for i, x in enumerate(roots, 1) if i % q):
                break
        z = pow(y, q+1 if step % 2 == 0 else 2, p*p)
        pair = mul([-y, 1], [-z, 1])
        h = [1]
        for _ in range(order+1):
            h = trim(mul(h, pair), p)
        f = mul(base, w)
        assert len(f)+t-1 <= d
        # Invert f on the two jets, in the power basis modulo h.
        cols = [remainder([0]*j+f, h, p) for j in range(t)]
        target = remainder(plus(a, b, -1), h, p)
        # a has zero first derivative at both points; subtract a's local
        # constant separately to preserve higher derivatives.
        for x, other in [(y, z), (z, y)]:
            e = [1]
            for _ in range(order+1):
                e = mul(e, [(-other) % p, 1])
            # Taylor inverse of (X-other)^(order+1) around x.
            s, power = [], [1]
            for i in range(order+1):
                c = (-1)**i*comb(order+i, i)*pow(x-other, -order-1-i, p)
                s = plus(s, power, c)
                power = mul(power, [-x, 1])
            target = remainder(plus(target, mul(e, s), -value(a, x, p)), h, p)
        rows = [[v[i] if i < len(v) else 0 for v in cols+[target]] for i in range(t)]
        for j in range(t):
            k = next(k for k in range(j, t) if rows[k][j] % p)
            rows[j], rows[k] = rows[k], rows[j]
            rows[j] = [u*pow(rows[j][j], -1, p) % p for u in rows[j]]
            for i in range(t):
                if i != j:
                    rows[i] = [(u-rows[i][j]*v) % p for u, v in zip(rows[i], rows[j])]
        b = plus(b, mul(f, [row[-1] for row in rows]), 1)
        lifts.append((p, y, z, roots))
        # Explicit homogeneous vector for these finite controls only.
        w = mul(w, [c-p if 2*c > p else c for c in h])
    diff = plus(b, a, -1)
    assert len(diff) <= d and not any(diff[:q])
    assert all(c % prod(band) == 0 for c in diff)
    assert b[0] == a[0] and b[n] == a[n] and min(b) > 0
    assert max(map(abs, diff))*n**3 < a[0]
    div = mul([1]*q, [1]*q)
    while len(diff) >= len(div):
        diff = plus(diff, [0]*(len(diff)-len(div))+div, -diff[-1])
    assert not diff
    for p, y, z, roots in lifts:
        assert {x for x in roots if not value(b, x, p)} == {y, z}
        # A zero linear factor in the norm pencil must start at y or z.
        hits = {y % p, z % p}
        positions = {u for u in range(2, n) if u % q and
                     any(pow(x, u, p) in hits for x in hits)}
        u = q+1 if pow(y, q, p) == pow(z, q, p) else 2
        assert positions == {u, pow(u, -1, n)}
        assert all(value(b, x, p*p) for x in (y, z))
        assert monic_gcd(b, derivative(b), p) == trim(mul([-y, 1], [-z, 1]), p)
        r = plus(b, a, -1)
        for _ in range(order):
            r = derivative(r)
            assert all(not value(r, x, p) for x in (y, z))
        assert (y*z) % p != 1
    print("model", q, order, [p for p, *_ in lifts],
          "height bits saved", a[0].bit_length()-max(map(abs, plus(b, a, -1))).bit_length())


if __name__ == "__main__":
    print(platform.python_version())
    budget_check()
    for q in [3, 5, 7, 11]:
        orbit_check(q)
    for q, p in [(3, 1531), (5, 4572551), (5, 19970551), (5, 343274051)]:
        assert is_prime(p) and (p-1) % (q*q) == 0
        actual(q, p)
    build(17, 1, 4)
    build(19, 2, 5)
