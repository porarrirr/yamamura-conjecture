"""Exact controls for research/strategies/harmonic-loewner.md (stdlib only)."""

from fractions import Fraction as Q
from math import comb, factorial, isqrt, lcm, prod


def primes(B):
    return [p for p in range(2, B+1) if all(p % d for d in range(2, isqrt(p)+1))]


def dets(matrix, all_leading):
    """Fraction-free elimination. Return every leading determinant, or just the last."""
    a = [row[:] for row in matrix]
    n = len(a)
    sign, prev = 1, 1
    out = [1]
    for i in range(n):
        if a[i][i] == 0:
            assert not all_leading
            k = next(j for j in range(i+1, n) if a[j][i])
            a[i], a[k] = a[k], a[i]
            sign *= -1
        pivot = a[i][i]
        for j in range(i+1, n):
            for k in range(i+1, n):
                a[j][k], rem = divmod(pivot*a[j][k] - a[j][i]*a[i][k], prev)
                assert rem == 0
        out.append(sign*pivot)
        prev = pivot
    return out if all_leading else out[-1]


def moments(n, a):
    """C, U from Laurent powers; h from polynomial remainder modulo C."""
    m = (n-1)//2
    powers = [[2], [0, 1]]
    for k in range(2, n+1):
        p = [0] + powers[-1]
        for j, x in enumerate(powers[-2]):
            p[j] -= x
        powers.append(p)
    c = [1] + [0]*m
    u = [sum(x*x for x in a)] + [0]*n
    for k in range(1, n+1):
        corr = sum(a[i]*a[i+k] for i in range(n-k+1))
        for j, x in enumerate(powers[k]):
            u[j] += corr*x
            if k <= m:
                c[j] += x
    assert c[-1] == 1
    h = []
    for _ in range(2*m-1):
        while len(u) > m:
            lead = u.pop()
            for j, x in enumerate(c[:-1]):
                u[len(u)-m+j] -= lead*x
        h.append(u[-1])
        u = [0] + u
    return h


def integral(n, j, H):
    """Integrate t^(m-j-2)(1-t)^2(1+t)(1+t^2)^j (1+t B(t))."""
    m = (n-1)//2
    y = Q(0)
    for k in range(j+1):
        for b, coeff in enumerate((1, -1, -1, 1)):
            d = m-j-2+2*k+b+1
            assert 0 < d < n
            y += coeff * comb(j, k) * ((1+H[d])/d - (H[n]-H[d])/(n-d))
    return y


def bound(n, s, L, H):
    m = (n-1)//2
    if 2*s <= m:
        dent = prod((2*j+1)*comb(2*j, j)**2 for j in range(s))
        return Q(L**(2*s), dent)
    ell = m-s
    K = Q(1) if ell == 0 else Q(64**ell * ell**ell * 16**(ell-1),
                               factorial(ell)*4**max(ell-2, 0)**2)
    return L**(2*s)*(1+H[n])**(2*m)*K


def vp(x, p):
    assert x
    d = 0
    while x % p == 0:
        x //= p
        d += 1
    return d


def depths(a, p, total, factors):
    """Exactly lift n-th roots at a split prime, precision p^(total+1)."""
    n = len(a)-1
    for g in range(2, p):
        x = pow(g, (p-1)//n, p)
        if all(pow(x, n//q, p) != 1 for q in factors):
            break
    else:
        raise AssertionError("no generator")
    P = p**(total+1)
    z = pow(x, p**total, P)
    assert pow(z, n, P) == 1
    ds = []
    for j in range(1, n):
        v = 0
        y = pow(z, j, P)
        for b in reversed(a):
            v = (y*v + b) % P
        ds.append(vp(v, p))
    assert sum(ds) == total
    return sorted(ds[i]+ds[-1-i] for i in range((n-1)//2))


def corank(matrix, p):
    a = [[x % p for x in row] for row in matrix]
    n = len(a)
    j = 0
    for k in range(n):
        t = next((t for t in range(j, n) if a[t][k]), None)
        if t is None:
            continue
        a[t], a[j] = a[j], a[t]
        inv = pow(a[j][k], -1, p)
        for i in range(j+1, n):
            mul = a[i][k]*inv % p
            for b in range(k, n):
                a[i][b] = (a[i][b]-mul*a[j][b]) % p
        j += 1
    return n-j


def band2(s, n, p):
    D = n-2*p
    R = (2*s) % D
    return min(R+1, D-R)//2


def band_tests(n, h, D, ps, counts, excess):
    m = (n-1)//2
    r = m//2
    for p in ps:
        if 2*p > n and p < n:
            for s in range(1, m+1):
                assert corank([h[i:i+s] for i in range(s)], p) == min(s, m-s)
                counts[0] += 1
        if n < 3*p and 2*p < n and p*p > n:
            for s in range(1, r+1):
                b = band2(s, n, p)
                assert corank([h[i:i+s] for i in range(s)], p) == b, (n, p, s, b)
                v = vp(D[s], p)
                assert v >= b
                if v > b and b:
                    excess.append((n, p, s, b, v))
                counts[1] += 1
                counts[2] += (b > 0)
                R = 2*s % (n-2*p)
                counts[3] += (R == 0)
                counts[4] += (R == n-2*p-1)
                d = m-p
                if d >= 2*s:
                    J = gram(d, s)
                    assert J > 0 and J.denominator % p
                    assert (v == s) == (J.numerator % p != 0)
                    c = lcm(*range(1, n+1))//p
                    dig = pow(c*c * pow(2, -1, p), s, p)
                    assert D[s]//(p**s) % p == dig*J.numerator*pow(J.denominator, -1, p) % p
                    counts[5] += 1
            for s in range(r+1, m+1):
                assert vp(D[s], p) >= max(0, band2(r, n, p)-(s-r))


def deep_test(q, p):
    """Exact second digit for A'=pF (unit multiple of LF) at a Band-2 prime."""
    n = q*q
    k = 1 << (n.bit_length()-1)
    m = (n-1)//2
    d, P = m-p, p*p
    assert n % 4 == 1 and 3*k <= 2*n and 4*n < 7*k
    assert n < 3*p and p > 2*d+1 and d >= 6
    assert all(p % e for e in range(2, isqrt(p)+1))
    # p H_t mod p^2: the nonmultiples in a complete p-block sum to zero after scaling.
    marks = sorted({t % p for t in [n] + list(range(m-5, m+7))})
    vals = {}
    pos = v = 0
    for y in marks:
        for i in range(pos+1, y+1):
            v = (v + pow(i, -1, p)) % p
        pos = y
        vals[y] = v

    def ph(t):
        return (p*vals[t % p] + sum(pow(j, -1, P) for j in range(1, t//p+1))) % P

    def coeff(t):
        return n*pow(t*(n-t), -1, P)*(p+ph(t)+ph(n-t)-ph(n)) % P

    h = [sum(comb(j, i)*(coeff(m-1-j+2*i)-coeff(m-j+2*i)) for i in range(j+1)) % P
         for j in range(5)]
    val = dets([h[i:i+3] for i in range(3)], False) % P
    assert val % p == 0 and val != 0
    assert band2(3, n, p) == 3
    J = gram(d, 3)
    assert J.numerator % p == 0 and J.denominator % p
    chi = pow(3*(pow(2, n, p)+1), (p-1)//2, p)
    assert chi in (1, p-1)
    print("q, p, D'_3/p^4 mod p, chi(|D_m|):", q, p, val//p, 1 if chi == 1 else -1)


def gram(d, s):
    def beta(x):
        return Q(2*(2*x+1), (x-1)*x*(x+1)*(x+2))
    moments = [sum(comb(j, k)*beta(d-j+2*k) for k in range(j+1)) for j in range(2*s-1)]
    T = lcm(*range(1, d+2*s+1)) if d <= 100 else lcm(*(x.denominator for x in moments))
    assert all((x*T).denominator == 1 for x in moments)
    matrix = [[int(T*x) for x in moments[j:j+s]] for j in range(s)]
    return Q(dets(matrix, False), T**s)


def gram_controls():
    # Common denominator E^s, E=prod_{a=-5}^6(d+a), gives degree <=33.
    for d in range(6, 40):
        x = 2*d+1
        formula = [(2*x, (1, 1)), (864*x*x, (2, 1, 2, 1)),
                   (518400*x**3*(109*x**4-2810*x*x+14221), (3, 3, 2, 3, 2, 1))]
        for s, (top, powers) in enumerate(formula, 1):
            bot = prod(((d-i)*(d+1+i))**a for i, a in enumerate(powers))
            assert gram(d, s) == Q(top, bot)
    print("Gram identities at 34 inputs each: 102")


def check():
    B = 10000
    ps = primes(B)
    count = [0]*6
    ranks, excess = [0]*6, []
    ties, contacts = [], []
    for n in range(5, 82, 4):
        m = (n-1)//2
        L = lcm(*range(1, n+1))
        M = prod(p for p in ps if n < 2*p < 2*n)
        a = [L]+[L//k for k in range(1, n+1)]
        h = moments(n, a)
        H = [Q(0)]
        for b in range(1, n+1):
            H.append(H[-1]+Q(1, b))
        for j in range(m-1):
            assert h[j] == L**2 * integral(n, j, H)
            count[0] += 1
        D = dets([h[i:i+m] for i in range(m)], True)
        # Independently compute det(A acting on Z[X]/(1+...+X^(n-1))).
        b = [a[0]+a[n]]+a[1:n]
        mat = [[b[(i-j) % n]-b[(n-1-j) % n] for j in range(n-1)] for i in range(n-1)]
        assert D[m] == (-1)**(m//2)*dets(mat, False)
        for s, delta in enumerate(D):
            assert (-1)**max(s-m//2, 0)*delta > 0
            assert delta % M**min(s, m-s) == 0
            assert abs(delta) <= bound(n, s, L, H)
            count[1] += 1
        band_tests(n, h, D, ps, ranks, excess)
        factors = [q for q in ps if n % q == 0]
        for p in ps:
            if p % n != 1:
                continue
            count[2] += 1
            v = [vp(x, p) for x in D]
            d = depths(a, p, v[-1], factors)
            if v[-1]:
                contacts.append((n, p, [x for x in d if x]))
            assert max(s for s, x in enumerate(v) if not x) == d.count(0)
            assert (v[-1] > 0 and v[-2] > 0) == (d[-2] > 0)
            for s in range(m+1):
                S = sum(d[:s])
                assert S <= v[s]
                count[3] += 1
                if s in (0, m) or d[s-1] < d[s]:
                    assert S == v[s]
                    count[4] += 1
                elif S != v[s]:
                    ties.append((n, p, s, S, v[s]))
            count[5] += len(d)
    assert contacts and ties
    print("n=5,9,...,81; split primes n<p<=10000")
    print("moments, determinants, (n,p), ordinates, vertices, pair depths:", *count)
    print("band-1, band-2 ranks, positive band-2 coranks, R=0, R=D-1, first digits:", *ranks)
    print("excess over positive band-2 corank:", len(excess), "first:", excess[:5])
    print("positive contacts:", len(contacts), "first:", contacts[:5])
    print("strict excess at ties:", len(ties), "first:", ties[:5])
    print("multiple depths or pairs:", [c for c in contacts if sum(c[2]) > 1])


if __name__ == "__main__":
    check()
    gram_controls()
    for root, prime in [(649, 168499), (1351, 815623)]:
        deep_test(root, prime)
