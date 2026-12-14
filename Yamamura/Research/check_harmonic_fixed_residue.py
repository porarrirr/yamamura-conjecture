"""Exact controls for harmonic-fixed-residue.md. Standard library only."""
from fractions import Fraction
from math import gcd, isqrt, lcm, prod
from platform import machine, python_version, system


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n) + 1))


def split_point(q):
    n = q*q
    p = n**3 + 1
    while not prime(p):
        p += n
    z = next(t for i in range(2, p) if (t := pow(i, (p-1)//n, p))
             and pow(t, q, p) != 1)
    assert pow(z, n, p) == 1
    return p, z


def mul(values, p):
    x = 1
    for v in values:
        x = x*v % p
    return x


def det(a, p):
    a = [row[:] for row in a]
    result = 1
    for i, row in enumerate(a):
        j = next((j for j in range(i, len(a)) if a[j][i] % p), None)
        if j is None:
            return 0
        if i != j:
            a[j], a[i] = a[i], a[j]
            result = -result
        row = a[i]
        result = result*row[i] % p
        for j in range(i+1, len(a)):
            r = a[j][i]*pow(row[i], -1, p) % p
            a[j] = [(x-r*y) % p for x, y in zip(a[j], row)]
    return result


def eliminant(x, y, s, t, q, p):
    # Fixed degree (2,4), even when a leading coefficient vanishes.
    u = 2**q
    f = [y*u, y-x, -x*u]
    g = [t*u, 0, t-s, 0, -s*u]
    return det([[0]*j + a + [0]*(6-len(a)-j)
                for a in (f, g) for j in range(7-len(a))], p)


def cycle(u, n):
    powers = [1]
    while (v := powers[-1]*u % n) != 1:
        powers.append(v)
    return powers


def coset_products(a, q, p):
    return {g: mul((a[(g+j*q) % (q*q)] for j in range(q)), p)
            for g in (1, -1, 2, -2)}


def cover(a, u, q, p):
    powers = cycle(u, q*q)
    assert len(powers) == q
    return {g: sum(mul((a[g*powers[(i+j) % q] % (q*q)]
                        for j in range(0, q, 2)), p) for i in range(q)) % p
            for g in (1, -1, 2, -2)}


def check_bands(q):
    n = q*q
    p, z = split_point(q)
    y = pow(z, q, p)
    units = [i for i in range(n) if i % q]
    a = {i: 0 for i in units}
    counts = [0]*3
    for k in (1, 2, 3):
        a = {i: (v+pow(z, k*i, p)*pow(k, -1, p)) % p for i, v in a.items()}
        c = coset_products(a, q, p)
        opposite = (c[1]**2*c[-2] - c[-1]**2*c[2]) % p
        if k < 3:
            assert (opposite == 0) == (k == 1)
            for u in units:
                if u % q == q-1:
                    assert all((u*g) % q == (-g) % q for g in c)
                    counts[0] += 1
                    continue
                h = cycle(u, n)
                if len(h) % 2:
                    continue
                diff = mul((a[i] for i in h[::2]), p)-mul((a[i] for i in h[1::2]), p)
                assert (diff == 0) == (k == 1)
                counts[1] += 1
        for j in range(1, q):
            u = 1+q*j
            w = cover(a, u, q, p)
            if k == 1:
                assert not any(w.values())
            else:
                for g in (1, 2):
                    x = pow(y, g, p)
                    assert w[g] == pow(x, 2, p)*w[-g] % p and w[g]
                    if k == 2:
                        r = pow(x, j*((q+1)//2), p)
                        assert w[g]*pow(2, (q-1)//2, p)*(r+pow(r, -1, p)) % p == q*x % p
                        assert c[g] == x*(1+pow(2, -q, p)*x) % p
            args = [w[g]**2*c[-g] % p for g in (1, -1, 2, -2)]
            assert bool(eliminant(*args, q, p)) == (k == 3)
            counts[2] += 1
    # Pair coverage for every individual monomial of W, independent of a.
    for j in range(1, q):
        h = cycle(1+q*j, n)
        for i in range(q):
            selected = {h[(i+k) % q] for k in range(0, q, 2)}
            assert all(x in selected or h[(k+1) % q] in selected for k, x in enumerate(h))
            # Powers in Y after X_i = Y_i Y_{i/u}.
            exps = [int(x in selected)+int(h[(k+1) % q] in selected)
                    for k, x in enumerate(h)]
            assert sorted(exps) == [1]*(q-1)+[2]
    return counts


def reduce_upper(a, q):
    n, d = q*q, q*q-q
    v = [0]*n
    for i, c in enumerate(a):
        v[i % n] += c
    return [x-v[d+i % q] for i, x in enumerate(v[:d])]


def multiply(a, b, q):
    v = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return reduce_upper(v, q)


def check_actual(q):
    """Compute (6) on the full A over Z[zeta], without any finite-field ratios."""
    n, d = q*q, q*q-q
    L = lcm(*range(1, n+1))
    a = [L]+[L//i for i in range(1, n+1)]
    zero = [0]*d
    one = [1]+[0]*(d-1)

    def lin(*terms):
        return [sum(r*v[i] for r, v in terms) for i in range(d)]

    def times(*args):
        v = one
        for u in args:
            v = multiply(v, u, q)
        return v

    def conjugate(g):
        v = [0]*n
        for i, c in enumerate(a):
            v[g*i % n] += c
        return reduce_upper(v, q)

    xs = {g: conjugate(g) for g in range(n) if g % q}
    gs = (1, -1, 2, -2)
    cs = {g: times(*(xs[(g+i*q) % n] for i in range(q))) for g in gs}
    m1, m2 = [prod(p for p in range(n//(k+1)+1, n//k+1) if prime(p))
              for k in (1, 2)]
    for j in range(1, q):
        h = cycle(1+q*j, n)
        es = []
        for g in gs:
            w = zero
            for i in range(q):
                term = times(*(xs[g*h[(i+r) % q] % n] for r in range(0, q, 2)))
                w = lin((1, w), (1, term))
            assert all(v % m1 == 0 for v in w)
            es.append(times(w, w, cs[-g]))
        x, y, s, t = es
        # Sylvester determinant by minors, subset of the columns already used.
        f = [lin((2**q, y)), lin((1, y), (-1, x)), lin((-2**q, x))]
        g = [lin((2**q, t)), zero, lin((1, t), (-1, s)), zero, lin((-2**q, s))]
        minors = {0: one}
        for row in ([zero]*i+r+[zero]*(6-len(r)-i) for r in (f, g)
                    for i in range(7-len(r))):
            nxt = {}
            for mask, v in minors.items():
                for i, entry in enumerate(row):
                    bit = 1 << i
                    if mask & bit or not any(entry):
                        continue
                    sign = (-1)**((mask >> i).bit_count())
                    key = mask | bit
                    nxt[key] = lin((1, nxt.get(key, zero)), (sign, times(v, entry)))
            minors = nxt
        res = minors[63]
        assert any(res) and all(v % (m1**12*m2) == 0 for v in res)
    return q-1


def inverse(a, q):
    # Solve the power-basis multiplication system over Q.
    d = len(a)
    cols = [reduce_upper([0]*i+a, q) for i in range(d)]
    mat = [list(map(Fraction, row)) + [Fraction(int(i == 0))]
           for i, row in enumerate(zip(*cols))]
    for i in range(d):
        j = next(j for j in range(i, d) if mat[j][i])
        mat[i], mat[j] = mat[j], mat[i]
        row = [v/mat[i][i] for v in mat[i]]
        for j in range(d):
            if j != i:
                mat[j] = [v-mat[j][i]*u for v, u in zip(mat[j], row)]
        mat[i] = row
    return [row[-1] for row in mat]


def check_tags(q):
    n, d = q*q, q*q-q
    L = lcm(*range(1, n+1))
    M, short = 1, [0]*d
    for ell in range(q+1, n):
        if prime(ell):
            f = [0]*n
            for i in range(1, n//ell + 1):
                f[i*ell] = L//ell*pow(i, -1, ell)
            short = [v+M*((u-v)*pow(M, -1, ell) % ell)
                     for u, v in zip(reduce_upper(f, q), short)]
            M *= ell
    for t in (1, 1+q):
        a = reduce_upper([L*t]+[L//i for i in range(1, n+1)], q)
        assert short == [x % M for x in a]
        digit = [0]*n
        digit[0] = L*t+L//n
        for j in range(1, q):
            digit[q*j] = (L//q)*pow(j, -1, n)
        digit = reduce_upper(digit, q)
        assert not any((x-y) % q**3 for x, y in zip(a, digit))
        # Control ideals (a_t); these are not claimed to be packets of pairs.
        inv = inverse(a, q)
        m = lcm(*(x.denominator for x in inv))
        assert gcd(m, M*q) == 1
        h = [int(m*x) for x in inv]
        recovered = []
        for j in range(d):
            b = reduce_upper([0]*j+h, q)
            w = [(v*pow(m, -1, M)+M//2) % M-M//2
                 for v in multiply(b, short, q)]
            assert [m*v for v in w] == multiply(b, a, q)
            assert all((x-m*y) % q**3 == 0 for x, y in zip(multiply(b, digit, q), w))
            c = multiply(w, reduce_upper([0]*((n-j) % n)+a, q), q)
            assert c == a
            # Trace to Q(zeta_q) selects indices divisible by q.
            trace = [q*x for x in c[::q]]
            hq = [L//q]+[L//i for i in range(1, q)]
            diff = [v-(x-hq[-1]) for v, x in zip(trace, hq)]
            assert diff == [q*L*t]+[0]*(q-2)
            recovered.append(t)
        assert len(recovered) == d
    return 2*d


def root_floor(a, k):
    lo, hi = 0, 1 << ((a.bit_length()+k-1)//k)
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**k <= a:
            lo = m
        else:
            hi = m
    return lo


def band_bounds(q):
    # All logs are base 2 in units 1/32. No products with n-bit factors.
    n = q*q
    flags = bytearray(b'\x01')*((n+1)//2)
    flags[0] = 0
    for i in range(1, (q+1)//2):
        if flags[i]:
            p = 2*i+1
            start = p*p//2
            flags[start::p] = bytearray((len(flags)-1-start)//p+1)

    def count(lo, hi):
        return flags.count(1, lo//2, (hi+1)//2) + int(lo <= 2 <= hi)

    def logs(lower, upper):
        # lower < p <= upper; buckets [2^(k/32), 2^((k+1)/32)).
        total = 0
        lo = lower+1
        for k in range(32*upper.bit_length()):
            hi = min(upper, root_floor((1 << (k+1))-1, 32))
            if hi >= lo:
                total += k*count(lo, hi)
                lo = hi+1
                if lo > upper:
                    break
        return total, total+count(lower+1, upper)

    bands = [logs(n//(j+1), n//j)[0] for j in (1, 2, 3)]
    L_hi = sum(logs(1, root_floor(n, j))[1] for j in range(1, n.bit_length()))
    H_hi = L_hi + (n+1).bit_length()*32
    return bands, H_hi


def check_gaps(q):
    assert prime(q)
    n, d = q*q, q*q-q
    (m1, m2, m3), H = band_bounds(q)
    cases = [('order4', 2, 4, 2, 1, 0, m2, 3),
             ('opposite', 3*q, 6*q, 2, 1, 0, m2, 3),
             ('same', 12*q+6, 24*q, 720*(2**q+1)**6*q**12, 12, 1, m3, 11)]
    for name, h, r, coeff, j, k, band, height in cases:
        # Strictly positive margin in the nonzero test, and saving in log_2 m.
        cost = coeff.bit_length() + r*(2*d).bit_length()
        margin = band - 32*(cost+h*height.bit_length())
        gain = j*m1+k*m2-32*(cost+h*(2*d).bit_length())-(h-r//2)*H
        assert margin > 0 and gain > 0
        print(name, 'nonzero margin bits >=', margin//32,
              'saved bits >=', gain*d//(32*r))


if __name__ == '__main__':
    print(python_version(), system(), machine())
    qs = [q for q in range(5, 44) if prime(q)]
    rows = [check_bands(q) for q in qs]
    print('bands', qs, 'counts (opposite, even, same)', list(map(sum, zip(*rows))))
    print('actual eliminants', sum(check_actual(q) for q in (5, 7)))
    print('trace controls', sum(check_tags(q) for q in (3, 5, 7)))
    assert band_bounds(43)[0] == [sum((p**32).bit_length()-1
                                     for p in range(43**2//(i+1)+1, 43**2//i+1)
                                     if prime(p)) for i in (1, 2, 3)]
    check_gaps(10009)
