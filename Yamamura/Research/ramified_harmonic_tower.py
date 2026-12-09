#!/usr/bin/env python3
"""Exact modular multiplication determinants; no p-adic root approximation."""
from math import gcd


def vp(x, p):
    assert x != 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def coeffs(n, p, h, constant, modulus):
    c = [constant % modulus] + [0]*n
    for k in range(1, n+1):
        v = vp(k, p)
        assert v <= h
        c[k] = p**(h-v)*pow(k//p**v, -1, modulus) % modulus
    return c


def geom_res(c, n, p, precision):
    """det multiplication by c on (Z/p^precision)[X]/G_n."""
    mod = p**precision
    a = c[:n]
    a[0] = (a[0]+c[n]) % mod
    M = [[(a[(i-j)%n]-a[(n-1-j)%n]) % mod
          for j in range(n-1)] for i in range(n-1)]
    vtot, unit = 0, 1
    for j in range(n-1):
        choices = [(vp(M[i][j], p), i) for i in range(j,n-1) if M[i][j]]
        if not choices:
            return 0
        v, i = min(choices)
        if i != j:
            M[i], M[j] = M[j], M[i]
            unit = -unit
        fac = p**v
        if v:
            vtot += v
            if vtot >= precision:
                return 0
            mod //= fac
            for i in range(j,n-1):
                M[i][j] //= fac
                for k in range(j+1,n-1):
                    M[i][k] %= mod
            unit %= mod
        pivot = M[j][j] % mod
        unit = unit*pivot % mod
        inv = pow(pivot,-1,mod)
        for i in range(j+1,n-1):
            f = M[i][j]*inv % mod
            M[i][j] = 0
            if f:
                for k in range(j+1,n-1):
                    M[i][k] = (M[i][k]-f*M[j][k]) % mod
    return unit*p**vtot % p**precision


def logp(d,p):
    h = 0
    while p**(h+1) <= d:
        h += 1
    return h


def base(d,p,a):
    h = logp(d,p)
    mod = p**(h+2)
    b = coeffs(d,p,h,p**(h+1) if a == 1 else 0,mod)
    r = geom_res(b,d,p,h+2)
    w = sum(b) % mod
    if not r or not w:
        return None
    return vp(r,p), vp(w,p), r//p**vp(r,p)%p, w//p**vp(w,p)%p


def check(d,p,a):
    b = base(d,p,a)
    if b is None:
        return None
    u,w,U,W = b
    q = p**a
    n = d*q
    V = q*u+(q-1)*w
    unit = pow(U,q,p)*pow(W,q-1,p)%p
    actual = geom_res(coeffs(n,p,logp(n,p),p**logp(n,p),p**(V+1)),n,p,V+1)
    assert actual == unit*p**V, (d,p,a,V,unit,actual)
    return u,w,V,unit


def main():
    checked = singular = skipped = 0
    for p in (3,5,7,11,13):
        for a in (1,2,3):
            for d in range(1,101//p**a+1,2):
                if gcd(d,p)>1 or d*p**a<3:
                    continue
                z = check(d,p,a)
                if z is None:
                    skipped += 1
                else:
                    checked += 1
                    singular += z[0]>0 or z[1]>0
    print('direct checks',checked,'singular',singular,'excluded by sufficient test',skipped)
    print('d=25,p=11,a>=2:',base(25,11,2))
    u,w,U,W=base(25,11,2)
    assert u == 1 and w == 0
    print('direct n=275:',check(25,11,1))
    towers=[]
    for d in (9,25,49,81):
        for p in (3,5,7,11,13,17,19,23,29,31):
            if d%p==0 or p>d: continue
            b=base(d,p,2)
            if b is not None and b[0]%2:
                towers.append((d,p,b))
    print('singular square towers (p<=d):',towers)
    # Higher valuation controls: these are NOT asserted to transfer.
    controls=[(d,p) for d in range(3,40,2) for p in (3,5,7,11) if d%p and base(d,p,2) is None]
    print('excluded base controls:',controls)


if __name__ == '__main__':
    main()
