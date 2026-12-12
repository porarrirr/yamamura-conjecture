#!/usr/bin/env python3
"""Replay the wild-layer norm formula using exact integer resultants."""
from math import comb
from flint import fmpz_mod_poly_ctx, fmpz_poly, fq_default_ctx


def vp(a, p):
    assert a
    d = 0
    while a % p == 0:
        a //= p
        d += 1
    return d


def logp(n, p):
    h = 0
    while n >= p:
        h += 1
        n //= p
    return h


def angular_order(p, y):
    if y == 1:
        return 1
    coeff = [0] + [y**b * pow(b, -2, p) for b in range(1, p)]
    observed = next(j for j in range(1, p)
                    if sum(comb(b, j) * coeff[b] for b in range(j, p)) != 0)
    H = sum(y**b * pow(b, -1, p) for b in range(1, p))
    assert observed == (1 if H != 0 else 3 if y**p == y else 2)
    return observed


def fold(n, p, k, precision, root, quotient=None):
    """Directly sum p^h F_n(y t) in t modulo t^(p^k)-1."""
    h = logp(n, p)
    modulus, size = p**precision, p**k
    coeff = [0] * size
    coeff[0] = p**h
    yj = 1
    m = n // p**vp(n, p)
    if quotient is None:
        powers = [pow(root, i, modulus) for i in range(m)]
    else:
        powers = [root**0]
        for _ in range(1, m):
            powers.append((powers[-1] * root) % quotient)
    for j in range(1, n+1):
        v = vp(j, p)
        if h-v < precision:
            yj = powers[j % m]
            coeff[j % size] += (p**(h-v) * pow(j // p**v, -1, modulus) % modulus) * yj
    if quotient is None:
        return [c % modulus for c in coeff]
    return [c % quotient for c in coeff]


def check_layer(n, p, k, residue, ext=None, tamed=None):
    s, h = vp(n, p), logp(n, p)
    m = n // p**s
    w = h+s-2*k+2-int(residue == 1 and ext is None)
    precision = max(7, w+3)
    mod = p**precision
    E = p**(k-1)*(p-1)
    if ext is None:
        y = pow(residue, p**(precision-1), mod)
        assert pow(y, m, mod) == 1
        F = fq_default_ctx(p, 1, 'x')
        r, f = angular_order(p, F(residue)), 1
        coeff = fold(n, p, k, precision, y)
        tame = sum(coeff) % mod
    else:
        F = fq_default_ctx(p, 2, 'x', modulus=fmpz_mod_poly_ctx(p)(ext))
        f = 2
        r = angular_order(p, F(residue))
        ctx = fmpz_mod_poly_ctx(mod)
        G, x = ctx(ext), ctx(residue)
        y = x.pow_mod(p**(2*(precision-1)), G)
        assert y.pow_mod(m, G) == ctx([1])
        coeff = fold(n, p, k, precision, y, G)
        tame = sum(coeff, ctx([0])) % G
    if tamed is not None:
        # Independent centering control, NOT the actual constant-one input.
        coeff[0] += p**tamed - tame
        tame = p**tamed if ext is None else ctx([p**tamed])
        if ext is None:
            coeff[0] %= mod
    if ext is None:
        d = vp(tame, p) if tame else precision
        B = fmpz_poly(coeff)
    else:
        d = min((vp(int(c), p) for c in tame.coeffs() if c), default=precision)
        B0 = fmpz_poly([int(c[0]) if hasattr(c, 'coeffs') else c for c in coeff])
        B1 = fmpz_poly([int(c[1]) if hasattr(c, 'coeffs') else 0 for c in coeff])
        # Integrally lift the quadratic ring norm before taking the wild resultant.
        B = B0**2-ext[1]*B0*B1+ext[0]*B1**2
    expected = f*E*d if d <= w else f*(E*w+p**(k-1)*r)
    cyclo = fmpz_poly([int(i % p**(k-1) == 0) for i in range(E+1)])
    N = int(cyclo.resultant(B))
    assert N and vp(N, p) == expected and N//p**expected % p == 1
    return d, w, r, expected


def check_moments():
    count = 0
    for p, y0, m in ((3, 1, 5), (11, 1, 7), (11, 3, 5), (19, 4, 9)):
        modulus = p**9
        y = pow(y0, p**8, modulus)
        assert pow(y, m, modulus) == 1
        z = pow(y, p, modulus)
        for a in range(3):
            L = m*p**a
            for c in (1, 2):
                P = p**c
                for b in range(1, min(P, 22)):
                    if b % p == 0:
                        continue
                    value = sum(pow(z, j, modulus)*pow(b+P*j, -1, modulus)
                                for j in range(L)) % modulus
                    if y == 1:
                        assert (value-L*pow(b, -1, modulus)) % p**(a+1) == 0
                    else:
                        lead = -P*L*pow(b*b*(z-1), -1, modulus)
                        assert (value-lead) % p**(a+2*c) == 0
                    count += 1
    return count


def hilbert_class(diag, p):
    valuation = sum(v for v, _ in diag)
    odd = sum(v % 2 for v, _ in diag)
    character = 1
    exponent = odd*(odd-1)//2*((p-1)//2)
    for v,u in diag:
        chi = pow(u, (p-1)//2, p)
        exponent += int(chi != 1)*(odd-v%2)
        character *= 1 if chi == 1 else -1
    return valuation % 2, character, (-1)**(exponent % 2)


def trace_diagonal(p, k, coeff, precision):
    """Orthogonal diagonalization of the full weighted Gram form over Q_p."""
    P = p**(k-1)
    e = P*(p-1)
    modulus = p**precision

    def trace_power(j):
        return e if j % (p*P) == 0 else -P if j % P == 0 else 0

    first = [sum(c*trace_power(j+i) for i,c in enumerate(coeff)) % modulus
             for j in range(p*P)]
    B = [[first[(i+j) % (p*P)] for j in range(e)] for i in range(e)]
    d, out = 0, []
    while B:
        size = len(B)
        u = next((i for i in range(size) if B[i][i] % p), None)
        if u is None:
            nz = next(((i,j) for i in range(size) for j in range(i) if B[i][j]%p), None)
            if nz is None:
                assert d+1 < precision
                B = [[x//p for x in row] for row in B]
                modulus //= p
                d += 1
                continue
            u,j = nz
            for i in range(size):
                B[u][i] = (B[u][i]+B[j][i]) % modulus
            for i in range(size):
                B[i][u] = (B[i][u]+B[i][j]) % modulus
        B[0],B[u] = B[u],B[0]
        for row in B:
            row[0],row[u] = row[u],row[0]
        inv = pow(B[0][0], -1, modulus)
        out.append((d,B[0][0]%p))
        for i in range(1,size):
            l = B[i][0]*inv % modulus
            for j in range(i,size):
                B[j][i] = B[i][j] = (B[i][j]-l*B[0][j]) % modulus
        B = [row[1:] for row in B[1:]]
    return out


def check_trace(n,p,k,x,center=None):
    s,h = vp(n,p),logp(n,p)
    m,P = n//p**s,p**(k-1)
    w = h+s-2*k+2-int(x==1)
    precision = max(15,w+8)
    mod = p**precision
    y = pow(x,p**(precision-1),mod)
    C = fold(n,p,k,precision,y)
    A = sum(C) % mod
    if center is not None:
        C[0] += p**center-A
        A = p**center
    if vp(A,p) <= w:
        b,r = A*P,0
        small = [b]
    else:
        if x==1:
            r,c=1,-m
        else:
            z = pow(x,p**k,p)
            Y = pow(x,P,p)
            r = angular_order(p,fq_default_ctx(p,1,'x')(Y))
            c = -m*pow(z-1,-1,p)*sum(
                comb(b,r)*pow(Y,b,p)*pow(b,-2,p) for b in range(r,p))
        c %= p
        assert c
        b = P*p**w*c
        small = [b*comb(r,j)*(-1)**(r-j) for j in range(r+1)]
    first = hilbert_class(trace_diagonal(p,k,C,precision),p)
    second = hilbert_class(trace_diagonal(p,k,
                [C[i]-y*C[i-1] for i in range(len(C))],precision),p)
    small_second = ([a*(1-y) for a in small] if x!=1
                    else [a-b for a,b in zip(small+[0],[0]+small)])
    assert first == hilbert_class(trace_diagonal(p,1,small,precision),p)
    assert second == hilbert_class(trace_diagonal(p,1,small_second,precision),p)
    def tame_lines(b,r):
        e=p-1
        if r%2:
            planes=e//2
            rows=[]
        else:
            planes=(e-2)//2
            rows=[(vp(z,p),(z//p**vp(z,p))%p) for z in (e*b,-p*e*b)]
        rows += [(0,1),(0,p-1)]*planes
        return hilbert_class(rows,p)
    assert first == tame_lines(b,r)
    assert second == (tame_lines(-b,r+1) if x==1 else tame_lines(b*(1-y),r))
    return first, second


if __name__ == '__main__':
    # The first two controls are deliberately not odd-square degrees.
    assert check_layer(10285, 11, 2, 3) == (3, 3, 1, 330)
    assert check_layer(847, 11, 2, 1) == (4, 1, 1, 121)
    assert check_layer(847, 11, 1, 1) == (4, 3, 1, 31)
    for n, p, y in ((111**2,37,26), (465**2,31,7), (117**2,3,1)):
        for k in range(1, vp(n,p)+1):
            d,w,r,valuation = check_layer(n,p,k,y)
            assert d == 1 and d <= w and valuation == p**(k-1)*(p-1)
    # Artificially centered angular controls for all r; not evidence about F_n depth.
    assert check_layer(9*11**2,11,2,1,tamed=4) == (4,1,1,121)
    assert check_layer(5*11**2,11,2,3,tamed=4) == (4,2,1,231)
    assert check_layer(29*59,59,1,4,tamed=3) == (3,2,3,119)
    assert check_layer(15*11,11,1,[3,1],ext=[2,7,1],tamed=3) == (3,3,2,60)
    assert check_layer(15*11,11,1,[3,1],ext=[2,7,1],tamed=4) == (4,3,2,64)
    for row in ((847,11,2,1,None), (10285,11,2,3,None), (605,11,2,3,4),
                (81,3,4,1,None), (1711,59,1,4,3)):
        print('trace',row,check_trace(*row))
    print('16 exact wild cyclotomic norms, 10 Hasse comparisons; modular moment checks:',
          check_moments())
