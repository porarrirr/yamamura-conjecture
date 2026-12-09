import math
import sympy as S
from collections import Counter

x = S.Symbol('x')

def vp(a, p, K):
    if a == 0:
        return K
    t = 0
    while a % p == 0:
        a //= p
        t += 1
    return t

def smith_exponents(mat, p, K):
    mod = p**K
    M = [[int(x) % mod for x in row] for row in mat]
    r = len(M)
    out = []
    for k in range(r):
        t, i, j = min((vp(M[i][j], p, K), i, j)
                      for i in range(k, r) for j in range(k, r))
        if t == K:
            return out + [K]*(r-k)
        M[i], M[k] = M[k], M[i]
        for row in M:
            row[j], row[k] = row[k], row[j]
        u = pow(M[k][k]//p**t, -1, mod)
        M[k] = [(a*u) % mod for a in M[k]]
        for i in range(k+1, r):
            q = M[i][k]//p**t
            for j in range(k, r):
                M[i][j] = (M[i][j]-q*M[k][j]) % mod
        out.append(t)
    return out

def matrix(n, d, p, K):
    mod = p**K
    L = math.lcm(*range(1, n+1))
    c = [0]*d
    c[0] = L % mod
    for k in range(1, n+1):
        c[k%d] = (c[k%d] + L//k) % mod
    phi = [int(v) for v in reversed(S.Poly(S.cyclotomic_poly(d, x), x).all_coeffs())]
    r = len(phi)-1
    def reduce(a):
        a = a[:] + [0]*max(0, r-len(a))
        for i in range(len(a)-1, r-1, -1):
            b = a[i] % mod
            for j in range(r):
                a[i-r+j] = (a[i-r+j]-b*phi[j]) % mod
        return a[:r]
    cols = []
    c = reduce(c)
    for _ in range(r):
        cols.append(c)
        c = reduce([0]+c)
    return list(map(list, zip(*cols)))

def check_prefix(n, p, ds, K=16):
    E = 0
    while p**(E+1) <= n:
        E += 1
    profiles = {}
    for d in ds:
        j = vp(d, p, K)
        m = d//p**j
        h = int(S.totient(p**j))
        t = E-j+1
        a = smith_exponents(matrix(n,d,p,K),p,K)
        b = smith_exponents(matrix(n,m,p,K),p,K)
        assert max(a+b) < K
        assert sorted(min(i,t) for i in a) == sorted(min(i,t) for i in b for _ in range(h))
        assert sum(a)%2 == sum(max(0,i-t) for i in a)%2
        if sum(a)%2:
            f = int(S.n_order(p,m)) if m>1 else 1
            assert f%2 and sum(a) >= f*(h*t+1)
        print('prefix PASS',n,p,d,t,sum(a))
        profiles[d] = a
    return profiles

if __name__ == '__main__':
    a = check_prefix(21,3,[3,21])
    assert a[3] == [2,3]
    b = check_prefix(13225,5,[5,25])
    assert b[5] == [1]*4 and b[25] == [1]*20
    c = check_prefix(13689,3,[3,9,27,81,39,117])
    for d, h in [(3,2),(9,6),(27,18),(81,54)]:
        assert c[d] == [1]*h
    for profiles,d,e,expected in [(b,5,25,80),(c,3,9,12),
                                   (c,9,27,108),(c,27,81,972)]:
        assert sum(min(i,j) for i in profiles[d] for j in profiles[e]) == expected
