"""Exact exterior-norm obstruction certificate, Python standard library only."""
from itertools import combinations
from math import gcd, lcm


def factors(n):
    n = abs(n)
    assert n > 0
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        out[n] = 1
    return out


def det(M):
    M = [row[:] for row in M]
    s, prev = 1, 1
    for k in range(len(M)-1):
        r = next((r for r in range(k, len(M)) if M[r][k]), None)
        if r is None:
            return 0
        if r != k:
            M[k], M[r] = M[r], M[k]
            s = -s
        b = M[k][k]
        for i in range(k+1, len(M)):
            for j in range(k+1, len(M)):
                v = b*M[i][j] - M[i][k]*M[k][j]
                assert v % prev == 0
                M[i][j] = v//prev
            M[i][k] = 0
        prev = b
    return s*M[-1][-1]


def exterior_certificate(m, d):
    L = lcm(*range(1, m+1))
    A = L//m
    C = [[0]*(m-1) for _ in range(m-1)]
    for i in range(m-2):
        C[i+1][i] = A
    for i in range(m-1):
        C[i][-1] = -(L//(i+1))
    I = list(combinations(range(m-1), d))
    W = [[(A**d if i == j else 0) -
          det([[C[r][c] for c in J] for r in K])
          for j, J in enumerate(I)] for i, K in enumerate(I)]
    return det(W)


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def divmod_poly(a, b, p):
    a = trim(a[:])
    assert b
    q = [0]*max(0, len(a)-len(b)+1)
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        i = len(a)-len(b)
        c = a[-1]*inv % p
        q[i] = c
        for j, v in enumerate(b):
            a[i+j] = (a[i+j]-c*v) % p
        trim(a)
    return trim(q), a


def gcd_poly(a, b, p):
    while b:
        a, b = b, divmod_poly(a, b, p)[1]
    return [v*pow(a[-1], -1, p)%p for v in a] if a else []


def mulmod(a, b, f, p):
    if not a or not b:
        return []
    c = [0]*(len(a)+len(b)-1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            c[i+j] = (c[i+j]+v*w)%p
    return divmod_poly(c, f, p)[1]


def xp(e, f, p):
    x, r = divmod_poly([0,1], f, p)[1], [1]
    while e:
        if e&1:
            r = mulmod(r, x, f, p)
        x = mulmod(x, x, f, p)
        e //= 2
    return r


def minus_one(a,p):
    a = a[:] or [0]
    a[0] = (a[0]-1)%p
    return trim(a)


def band(n,p):
    q = 1
    while q*p <= n:
        q *= p
    return n//q, q


def norm_one_factors(m,d,p):
    h = [pow(k,-1,p) for k in range(1,m+1)]
    N = (p**d-1)//(p-1)
    g = gcd_poly(h, minus_one(xp(N,h,p),p),p)
    # X^N-1 is squarefree; remove all proper-divisor degrees.
    for r in factors(d):
        bad = gcd_poly(g, minus_one(xp(p**(d//r)-1,g,p),p),p) if len(g)>1 else [1]
        g, rem = divmod_poly(g,bad,p)
        assert not rem
    if len(g) == 1:
        return None
    assert len(g) == d+1  # unique degree-d irreducible in these finite cases
    order = N
    for r in factors(N):
        while order%r == 0 and xp(order//r,g,p) == [1]:
            order //= r
    assert xp(order,g,p) == [1]
    assert all(xp(order//r,g,p) != [1] for r in factors(order))
    return order


def main():
    rows = []
    cases = 0
    for m in range(2,8):
        for d in range(2,m):
            E = exterior_certificate(m,d)
            assert E
            ps = [p for p in factors(E) if p>m]
            print('E',m,d,ps)
            for p in ps:
                cases += 1
                o = norm_one_factors(m,d,p)
                if o is not None:
                    rows.append((m,p,d,o))
    print('candidate (m,d,p) triples:',cases)
    print('norm-one factors (m,p,d,order):',rows)
    live = sorted((m,p,o) for m,p,d,o in rows if gcd(o,p-1)==1)
    assert live == [(5,11,3),(6,19,5),(6,29,871),(7,17,9),(7,43,3500201)]
    for m,p,o in live:
        fs = factors(o)
        if len(fs)==1:
            ell,a = next(iter(fs.items()))
            if a <= 2:
                assert band(ell*ell,p)[0] != m
        # Real positive examples for n≡1 mod4 with the required band.
        q=p
        while True:
            n=((m*q+o-1)//o)*o
            while n<(m+1)*q:
                if n%4==1 and gcd(n,p*(p-1))==1:
                    break
                n+=o
            if n<(m+1)*q:
                break
            q*=p
        assert band(n,p)==(m,q)
        h=[pow(k,-1,p) for k in range(1,m+1)]
        g=gcd_poly(h,minus_one(xp(n,h,p),p),p)
        assert len(g)>1
        print('actual singular seed:',m,p,o,n)
    # Independent full-degree gcd against q F_n, not exterior determinants.
    checks=0
    for p in [3,5,7,11,13,17,19,23,29,31,37,41,43,47]:
        for n in range(5,601,4):
            m,q=band(n,p)
            if q==1 or not (2<=m<=7) or gcd(n,p*(p-1))!=1:
                continue
            f=[0]*(n+1)
            for k in range(1,n+1):
                a,b=q,k
                while b%p==0:
                    a//=p; b//=p
                f[k]=a*pow(b,-1,p)%p
            actual=len(gcd_poly(trim(f),[1]*n,p))>1
            expected=any(m==mm and p==pp and n%o==0 for mm,pp,o in live)
            assert actual==expected,(n,p,m)
            checks+=1
    print('independent full-degree checks:',checks)


if __name__=='__main__':
    main()
