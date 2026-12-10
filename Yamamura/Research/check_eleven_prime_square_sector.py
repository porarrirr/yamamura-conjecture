#!/usr/bin/env python3
"""Independent SymPy irreducibility, determinant norms, and actual folded resultants."""
from math import gcd, lcm
from subprocess import check_output
from sys import argv
from sympy import Poly, Symbol

P = 11
X = Symbol("X")
ONE = Poly(1, X, modulus=P)
VAR = Poly(X, X, modulus=P)
PERIODS = [1, 5, 5, 120, 15, 80525, 1330, 9743585, 885780, 60]


def modpow(a, n, f):
    ans = ONE
    while n:
        if n & 1:
            ans = (ans*a) % f
        a = a*a % f
        n >>= 1
    return ans


def product_geom(a, n, f):
    # Binary concatenation of (power, geometric sum) does not divide by a-1.
    pw, s = ONE, 0*ONE
    t, u = a, ONE
    while n:
        if n & 1:
            s, pw = (s+pw*u) % f, pw*t % f
        u, t = (u+t*u) % f, t*t % f
        n >>= 1
    return s


def norm(f, g):
    d = f.degree()
    a = [[int((g*VAR**j % f).nth(i)) % P for j in range(d)] for i in range(d)]
    out = 1
    for j in range(d):
        k = next((i for i in range(j, d) if a[i][j]), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            out = -out
        u = a[j][j]
        out = out*u % P
        for i in range(j+1, d):
            s = a[i][j]*pow(u,-1,P)
            for l in range(j+1,d):
                a[i][l] = (a[i][l]-s*a[j][l]) % P
    return out % P


def leg(v):
    assert v
    return 1 if pow(v,5,P)==1 else -1


def band(n):
    w=1
    while w*P <= n:
        w*=P
    return w,n//w


def direct_fold(n, m, w):
    sums=[0]*m
    sums[0]=w%P
    for j in range(1,n+1):
        a,s=j,1
        while a%P==0:
            a//=P
            s*=P
        idx=j%m
        sums[idx]=(sums[idx]+w//s*pow(a,-1,P))%P
    return Poly.from_list(sums[::-1], X, modulus=P)


def main(binary):
    roots = [13,17,19,23,29,31,37,41,43,47,53,59,61,73,89,97,103,127,139,163,179,211,227]
    roots += [1009,1237,3169,11069,22307,190243,650011,2147483647]
    raw=check_output([binary,*map(str,roots)],text=True)
    rows={}
    for line in raw.splitlines():
        if line.startswith("sample"):
            _,b,q,s=line.split()
            rows[int(b),int(q)]=int(s)
        else:
            print(line)
    checks=folded=0
    for b,period in enumerate(PERIODS,1):
        K=Poly.from_list([pow(j,-1,P) for j in range(b,0,-1)],X,modulus=P)
        _,ls=K.factor_list()
        assert all(f.is_irreducible and modpow(VAR,period,f)==ONE for f,_ in ls)
        for q in roots:
            if gcd(q,period)!=1:
                continue
            comp=1
            for f,e in ls:
                comp=comp*pow(norm(f,product_geom(VAR,q*q,f)),e,P)%P
            assert leg(comp)==rows[b,q]
            checks+=1
            for A in [1,121]:
                w,j=band(A*q*q)
                if j!=b or q>47:
                    continue
                f=Poly.from_list([1]*(q*q), X, modulus=P)
                a=direct_fold(A*q*q,q*q,w)
                assert leg(int(f.resultant(a))%P)==rows[b,q]
                folded+=1
    print(f"{checks} independent determinant controls, {folded} direct true normalized folds")


if __name__=="__main__":
    main(argv[1])
