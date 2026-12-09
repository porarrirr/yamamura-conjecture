#!/usr/bin/env python3
"""Exact finite checks for polynomial-square complementary exponent witnesses.

Requires SymPy; no numerical approximation is used. These are tests of the
finite algebra, not of the Chebotarev/Lang-Weil or density conclusions.
"""
from sympy import factorint, primerange


def eval_poly(q, x):
    a = 0
    for v in reversed(q):
        a = a*x + v
    return a


def chi(x, p):
    z = pow(x % p, (p-1)//2, p)
    return -1 if z == p-1 else z


def witness_prime(r):
    return next(p for p in factorint((2**r+1)//3) if p % 4 == 3)


def check_pairs():
    polys = [(0,1), (1,0,2), (1,2,0,2), (3,-2,2,0,4), (1,0,0,0,2), (1,1,1)]
    tables = edges = conics = 0
    for r in primerange(5, 100):
        if r % 4 != 1:
            continue
        p = witness_prime(r)
        assert p > 3 and p % r == 1 and pow(-2,r,p) == 1 and (-2)%p != 1
        for q in polys:
            d = len(q)-1
            assert q[-1] % r
            vals = [eval_poly(q,t)**2 % r for t in range(r)]
            for c in [1,5,13]:
                if p == c or r == c:
                    continue
                sign = [chi(c*(1-pow(-2,c*v % r,p))*pow(3,-1,p),p) for v in vals]
                E = 0
                neg = 0
                for x,v in enumerate(vals):
                    if v == 0:
                        assert sign[x] == 0
                        continue
                    for y,w in enumerate(vals):
                        if (v+w) % r == 0:
                            assert sign[x] == -sign[y] != 0
                            E += 1
                            neg += sign[x] == -1
                assert 2*neg == E
                assert 4*d*sign.count(-1) >= E
                if q == (1,0,2):
                    i = next(a for a in range(r) if a*a % r == r-1)
                    solutions = sum((2*y*y+1-i*(2*x*x+1))%r == 0 for x in range(r) for y in range(r))
                    assert solutions == r-chi(i,r)
                    assert E >= solutions-4
                    conics += 1
                tables += 1
                edges += E
    print(f'{tables} residue tables; {edges} ordered complementary edges; {conics} exact conic counts')


def rem(a,b,p):
    a = [x%p for x in a]
    while a and a[-1]==0: a.pop()
    inv=pow(b[-1],-1,p)
    while len(a)>=len(b):
        k=len(a)-len(b); v=a[-1]*inv%p
        for j,z in enumerate(b): a[k+j]=(a[k+j]-v*z)%p
        while a and not a[-1]: a.pop()
    return a


def resultant(a,b,p):
    z=1
    while len(b)>1:
        c=rem(a,b,p)
        if not c: return 0
        m,n,k=len(a)-1,len(b)-1,len(c)-1
        z=z*pow(b[-1],m-k,p)*(-1 if m*n%2 else 1)%p
        a,b=b,c
    return z*pow(b[0],len(a)-1,p)%p if b else 0


def check_resultants():
    # Direct Euclidean full-degree resultants: no compressed formula in input.
    cases=neg=zero=ramified=0
    for p in [5,7,11,13,19,23,31,43]:
        for c in [1,5,13]:
            if c==p: continue
            for q in [(0,1),(1,0,2),(1,2,0,2)]:
                for t in range(1,14):
                    s=eval_poly(q,t); n=c*s*s
                    if n>2500 or s%2==0: continue
                    pe=p
                    while pe*p<=n: pe*=p
                    if not 2*pe<=n<3*pe: continue
                    A=[0]*(n+1)
                    # Mod p of p^e F_n via exact integer coefficient reduction.
                    for k in range(1,n+1):
                        u=k; pp=1
                        while u%p==0: u//=p; pp*=p
                        A[k]=(pe//pp)*pow(u,-1,p)%p
                    while A and not A[-1]: A.pop()
                    R=resultant([1]*n,A,p)
                    d=n
                    while d%p==0: d//=p
                    expect=pow(2,-(d-1),p)*(1-pow(-2,d,p))*pow(3,-1,p)%p
                    assert R==expect,(p,n,R,expect)
                    cases+=1; neg+=chi(d*R,p)==-1; zero+=R==0; ramified+=n%p==0
    print(f'{cases} direct full-degree resultants; {neg} negative; {zero} zero; {ramified} ramified')


if __name__=='__main__':
    check_pairs()
    check_resultants()
