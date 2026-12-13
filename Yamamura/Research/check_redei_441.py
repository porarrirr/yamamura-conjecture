#!/usr/bin/env python3
"""Strict-Q3 blind control for a specific overlapping-discriminant mask."""
from functools import reduce
from itertools import product
from math import gcd

from flint import fmpz as Z, fmpz_poly as P

N = 441
X = P([0, 1])
IDS = (3, 9, 21, 63, 147, 441)

def mul(u, v, t, k):
    a, b = u
    c, d = v
    return a*c+k*b*d, a*d+b*c+t*b*d

def norm(u, t, k):
    a, b = u
    return a*a+t*a*b-k*b*b

def relative(folded, d, field):
    phi = P.cyclotomic(d)
    polys = []
    for j in range(d):
        if gcd(j,d) != 1:
            continue
        if (j%3 != 1) if field == 3 else (Z(j).jacobi(21) != 1):
            continue
        perm = [0]*d
        for i,v in enumerate(folded):
            perm[i*j % d] = v
        polys.append(P(perm) % phi)
    while len(polys)>1:
        if len(polys)%2:
            polys.append(P([1]))
        polys = [polys[i]*polys[i+1] % phi for i in range(0,len(polys),2)]
    if field == 3:
        T = X**(d//3) % phi
        val = polys[0]
    else:
        T = (1+sum((Z(i).jacobi(21)*X**(i*(d//21)) for i in range(1,21)),P())) % phi
        val = 2*polys[0]
    j = next(j for j in range(1,len(T)) if T[j])
    b = val[j]//T[j]
    a = val[0]-b*T[0]
    assert val == a+b*T
    if field != 3:
        assert a % 2 == 0
        a //= 2
    return a,b

def sat(w,m):
    return w.gcd(pow(m,w.bit_length(),w))

def run():
    lcm=Z(1)
    for j in range(2,N+1):
        lcm=lcm.lcm(j)
    coeff=[lcm]+[lcm//j for j in range(1,N+1)]
    folded={d:[sum(coeff[i::d]) for i in range(d)] for d in (*IDS,7,49)}
    norms={d:P(folded[d]).resultant(P.cyclotomic(d)) for d in folded}
    K={d:relative(folded[d],d,3) for d in IDS}
    L={d:relative(folded[d],d,21) for d in IDS[2:]}
    assert all(norm(K[d],-1,-1)==norms[d] for d in K)
    assert all(norm(L[d],1,5)==norms[d] for d in L)
    from collections import Counter
    seen=Counter()
    for choices in product(range(2),range(2),*(range(3) for _ in L)):
        u=v=(Z(1),Z(0))
        C=norms[7]*norms[49]
        for d,ch in zip(IDS,choices):
            if ch==1:
                u=mul(u,K[d],-1,-1)
            elif ch==2:
                v=mul(v,L[d],1,5)
            else:
                C *= norms[d]
        g,h=u[0].gcd(u[1]),v[0].gcd(v[1])
        a,b=(x//g for x in u)
        c,d=(x//h for x in v)
        R,S=norm((a,b),-1,-1),norm((c,d),1,5)
        R//=sat(R,42)
        S//=sat(S,42)
        C1=sat(C,R)
        C2=sat(C//C1,S)
        seen[Z(b*(5*b-4*a)).jacobi(R*C1),Z(d*(d-c)).jacobi(S*C2)] += 1
    assert seen == {(1,1):324}
    print(N,dict(seen))

if __name__ == "__main__":
    run()
