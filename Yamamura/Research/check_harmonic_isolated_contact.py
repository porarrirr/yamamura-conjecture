"""Finite controls for harmonic-isolated-contact.md. Run with Python 3, no packages."""
from math import gcd, isqrt, lcm, prod
from random import Random
import platform

from check_harmonic_repeated_depth import data, primitive_lift, resultant, valuation, value


def shift_check(q, p):
    """Check all residues, then produce large excesses above each collision."""
    n = q*q
    A, _ = data(q)
    cap, m = 8, p**8
    z = primitive_lift(q, p, cap)
    roots = range(1, n)
    upper = [i for i in roots if i % q]
    h = {i: (value(A, pow(z, i, m), m)-A[0]) % m for i in roots}
    cut = {i: max(valuation(h[i]-h[j], p, cap) for j in roots if i != j) for i in upper}
    assert max(cut.values()) < 4
    cases = set()
    total = 0
    for t in list(range(p))+[((p**5-h[i])*pow(A[0], -1, m)) % m for i in upper if cut[i]]:
        r = {i: valuation(h[i]+t*A[0], p, cap) for i in roots}
        assert max(r.values()) < cap
        a = sorted((r[i] for i in upper), reverse=True)
        b = max(r[i] for i in roots if not i % q)
        g = max(0, a[0]-max(a[1], b))
        shared = sum(min(r[i], cut[i]) for i in upper)
        assert shared == sum(a)-g
        if t < p:
            total += shared
        if a[0] == 5 and g > 0:
            cases.add((a[1] > 0, b > 0))
    assert total <= sum(cut.values())
    assert (True, False) in cases and any(b for _, b in cases)
    print("shift", q, p, total, sorted(cases))


def mul(f, g):
    h = [0]*(len(f)+len(g)-1)
    nonzero = [(j, a) for j, a in enumerate(g) if a]
    for i, b in enumerate(f):
        if b:
            for j, a in nonzero:
                h[i+j] += b*a
    return h


def single_root(f, g, m):
    """Certify gcd over every residue field at once by unit pivots."""
    while g:
        if gcd(g[-1], m) != 1:
            return None
        inv = pow(g[-1], -1, m)
        f = f.copy()
        while len(f) >= len(g):
            a = f[-1]*inv % m
            for j, v in enumerate(g):
                f[len(f)-len(g)+j] = (f[len(f)-len(g)+j]-a*v) % m
            while f and not f[-1]:
                f.pop()
        f, g = g, f
    if len(f) == 2:
        return -f[0]*pow(f[1], -1, m) % m
    return None


def solve(rows, p):
    """Solve an augmented system of full row rank."""
    pivots = []
    for i, row in enumerate(rows):
        j = next(j for j, a in enumerate(row[:-1]) if a % p)
        pivots.append(j)
        inv = pow(row[j], -1, p)
        rows[i] = [v * inv % p for v in row]
        for k, r in enumerate(rows):
            if k != i and r[j]:
                rows[k] = [(v - r[j]*w) % p for v, w in zip(r, rows[i])]
    z = [0]*(len(rows[0])-1)
    for i, j in enumerate(pivots):
        z[j] = rows[i][-1]
    return z


def experiment(q):
    n, d = q*q, q*(q-1)
    A, phi = data(q)
    L = A[0]
    primes = [p for p in range(2, n+1) if all(p % i for i in range(2, isqrt(p)+1))]
    band = {p: p**a for p in primes for a in range(1, n.bit_length()+1)
            if n < 2*p**a <= 2*n}
    C = next(c for c in [1]+primes if c not in band and pow(c*(L//n), (q-1)//2, q) == 1)
    u = next(i for i in range(2, n) if len({pow(i, j, n) for j in range(d)}) == d)
    E = [q*(s+d//2) for s in range(q)]
    den = lcm(d, *E[1:])

    def reduce_poly(f, v=1):
        a = [0]*n
        for i, c in enumerate(f):
            a[i*v % n] += c
        return [a[i]-a[d+i%q] for i in range(d)]

    def xpower(k):
        return reduce_poly([0]*(k % n)+[1])

    def upper(b):
        return [C*c for c in reduce_poly(mul(b, reduce_poly(b, u)))]

    def moment(h, s):
        return sum(i*h[i] for i in range(s, len(h), q))

    def lift(p, prec):
        P = band[p]
        norm = (L//P)*pow(C, -1, p) % p
        c = (1-(-1)**((q-1)//2)*q)//4
        a, w = next((a, w) for w in range(p) for a in range(p)
                    if (a*a-a*w+c*w*w) % p == norm)
        f = [a]+[0]*(n-1)
        for i in range(1, (q+1)//2):
            f[q*(i*i % q)] = w
        b = reduce_poly([0]*(P*pow(1+u, -1, n) % n)+f)
        target = reduce_poly(A)
        h = upper(b)
        assert all((x-y) % p == 0 for x, y in zip(h, target))
        if prec == 1:
            return b

        def project(h):
            base = moment(h, 0)-E[0]*h[0]
            return h[1:q]+[base-moment(h, s) for s in range(1, q) if E[s] % p == 0]

        columns = [project([(L//P)*(v+w) for v, w in zip(xpower(P+j), xpower(P+u*j))])
                   for j in range(d)]
        for k in range(1, prec):
            diff = project([x-y for x, y in zip(target, upper(b))])
            assert all(a % (p**k) == 0 for a in diff)
            z = solve([list(row)+[a//(p**k)] for row, a in zip(zip(*columns), diff)], p)
            b = [(x+p**k*y) % (p**(k+1)) for x, y in zip(b, reduce_poly(mul(b, z)))]
        assert all(a % p**prec == 0 for a in project([x-y for x, y in zip(target, upper(b))]))
        return b

    D, F, lifts = 1, [0]*d, []
    for p in primes:
        power = 1
        while den % (p*power) == 0:
            power *= p
        if p == q:
            power = q*q
            b = [next(j for j in range(power) if (C*j*j-L//n) % power == 0)]+[0]*(d-1)
        elif p in band:
            power *= p
            k = 1
            while p**k < power:
                k += 1
            b = lift(p, k)
            if k > 1:
                lifts.append((p, k))
        elif power > 1:
            i = next(i for i in range(1, q) if (i+d//2) % p)
            b = xpower((q+i)*pow(1+u, -1, n))
        elif p**3 <= n*n or p == C:
            b, power = xpower(0), p
        else:
            continue
        F = [a+D*((v-a)*pow(D, -1, power) % power) for a, v in zip(F, b)]
        D *= power

    def representatives(b):
        h = upper(b)
        c0 = L+L//n-h[0]
        for use_moment in [True, False]:
            c = [c0]
            for s in range(1, q):
                if use_moment:
                    a, m = moment(h, 0)+E[0]*c0+L-moment(h, s), E[s]
                else:
                    a, m = d*c0+s*h[s]-L, d
                assert a % m == 0
                c.append(a//m)
            B = [a+b for a, b in zip(h+[0]*q, mul(phi, c))]+[L//n]
            B[0] -= L//n
            assert B[0] == L and reduce_poly(B) == h
            assert all((a-b) % prod(band) == 0 for a, b in zip(A, B))
            if use_moment:
                assert len({moment(B, s) for s in range(q)}) == 1
            else:
                assert len({(q-1)*sum(B[s::q])-(q-1)*sum(h[s::q])
                            -(s*h[s] if s else L) for s in range(q)}) == 1
            yield B

    rng = Random(q)
    for trial in range(1, 101):
        b = [a+D*rng.randrange(100) for a in F]
        reps = list(representatives(b))
        if q > 7:
            print(q, C, len(band), lifts)
            return
        R = resultant(phi, b)
        if gcd(R, L) != 1:
            continue
        y = single_root(phi, b, R)
        if y is None:
            continue
        z = pow(y, pow(u, -1, n), R)
        assert gcd(y**q-z**q, R) == gcd((y*z)**q-1, R) == 1
        if any(gcd(R, resultant([1]*q, B)) != 1 or any(
                gcd(R, value([i*B[i] for i in range(1, n+1)], root, R)) != 1
                for root in (y, z)) for B in reps):
            continue
        assert R > 1 and all(value(B, root, R) == 0 for root in (y, z) for B in reps)
        print(q, C, len(band), lifts, "trial", trial, "bits", R.bit_length())
        return
    raise AssertionError("No finite model found")


if __name__ == "__main__":
    print(platform.python_version())
    for q, p in [(5, 101), (7, 197), (11, 727), (13, 677)]:
        shift_check(q, p)
    for prime in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        experiment(prime)
