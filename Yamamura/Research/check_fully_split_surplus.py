"""Exact finite controls for the fully split surplus argument (standard library)."""
from math import gcd, isqrt, lcm, prod


def prime(t):
    return t >= 2 and all(t % j for j in range(2, isqrt(t)+1))


def conjugate(v, r):
    out = [0]*len(v)
    for j, a in enumerate(v):
        out[j*r % len(v)] = a
    return out


def cyclic(a, b):
    n = len(a)
    c = [0]*n
    for j, x in enumerate(a):
        if x:
            for k, y in enumerate(b):
                if y:
                    c[(j+k) % n] += x*y
    return c


def reduced(v, q):
    n = len(v)
    return [a-v[n-q+j%q] for j, a in enumerate(v[:-q])]


def matrix_cols(v, q):
    n = len(v)
    return [reduced(v[n-i:]+v[:n-i], q) for i in range(n-q)]


def determinant(cols):
    """Absolute determinant by fraction-free elimination."""
    a = [x[:] for x in cols]
    d, last = len(a), 1
    for i in range(d-1):
        j = next(k for k in range(i, d) if a[k][i])
        a[i], a[j] = a[j], a[i]
        for k in range(i+1, d):
            x = a[k][i]
            for j in range(i+1, d):
                a[k][j], r = divmod(a[k][j]*a[i][i]-x*a[i][j], last)
                assert not r
        last = a[i][i]
    return abs(a[-1][-1])


def index(cols, R):
    """Index of a span containing R Z^d. Reduce tails modulo R."""
    a = [x[:] for x in cols]
    d = len(a[0])
    answer = 1
    for i in range(d):
        a.append([R if t==i else 0 for t in range(d)])
        for j in range(i+1, len(a)):
            while a[j][i]:
                k = a[i][i] // a[j][i]
                a[i], a[j] = a[j], [x-k*y for x, y in zip(a[i], a[j])]
            for z in (i,j):
                for t in range(i+1,d):
                    a[z][t] %= R
        e = abs(a[i][i])
        assert e
        answer *= e
    return answer


def test(q):
    n, N = q*q, q*(q-1)
    L = lcm(*range(1, n+1))
    A = [L+L//n] + [L//j for j in range(1, n)]
    sigmas = []
    for ell in range(2, q):
        if prime(ell) and (q-1) % ell == 0:
            sigmas.append(next(u for u in range(2, n) if pow(u, ell, n) == 1))
    delta = {1:1}
    for u in sigmas:
        assert gcd(u-1,n) == 1
        delta.update({t*u%n:-s for t, s in delta.items()})
    gamma = sum(t*s for t, s in delta.items()) % n
    assert gamma == prod(1-u for u in sigmas) % n and gcd(gamma, n) == 1
    assert all(delta[t] == -delta[-t%n] for t in delta)
    y, B = gamma*pow(2,-1,n)%n, len(delta)//2
    # Every nonsplit residue class not reducing to 1 mod q kills Delta.
    nonsplit = 0
    for r in range(1,n):
        if r % q in (0,1):
            continue
        coset = {}
        for t,s in delta.items():
            v = t
            while True:
                coset[v] = coset.get(v,0)+s
                v = v*r % n
                if v == t:
                    break
        assert not any(coset.values())
        nonsplit += 1
    band = [p for p in range(n//2+1,n) if prime(p)]
    k = max(min(2*p-n,N-(2*p-n)) for p in band)
    assert 0 < 2*k <= N
    W = 1
    for p in band:
        raw = [v%p for v in A]
        assert [i for i,x in enumerate(raw) if x] == [p]
        plus, minus = [1]+[0]*(n-1), [1]+[0]*(n-1)
        for t, sign in delta.items():
            b = conjugate(raw, t)
            if sign > 0:
                plus = cyclic(plus, b)
            else:
                minus = cyclic(minus, b)
        assert minus == conjugate(plus,-1)
        assert all((plus[j] - minus[(j-2*y*p)%n])%p == 0 for j in range(n))
        defect = max(0, k-min(2*p-n,2*n-2*p))
        assert len({(i+2*p)%n for i in range(k)} & set(range(k))) == defect
        W *= p**defect
    msg = f"q={q} B={B} band={len(band)} killed={nonsplit} k={k}"
    if q <= 7:
        # Compute actual ideal indices for (b)/(bar b), not just signatures.
        b = [1]+[0]*(n-1)
        for t,s in delta.items():
            if s>0:
                b = cyclic(b, conjugate(A,t))
        d, c = matrix_cols(b,q), matrix_cols(conjugate(b,-1),q)
        R = determinant(c)
        J = index(d+c, R)
        assert R%J == 0
        D = R//J
        assert D**(2*k)*(2*k)**(2*k*N) >= W**N
        assert D % n == 1
        assert all(p % n == 1 or D%p for p in range(2,100000) if prime(p))
        msg += f" denominator_bits={D.bit_length()}"
    print(msg, "PASS", flush=True)


if __name__=="__main__":
    for q in (5,7,11,13,17,19,23,29,31):
        test(q)
