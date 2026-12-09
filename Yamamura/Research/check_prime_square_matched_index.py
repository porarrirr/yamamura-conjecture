"""Exact split-prime controls for the actual matched cubic collision index."""
from itertools import product
from math import isqrt


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def values(q, p, z):
    n = q*q
    assert prime(q) and prime(p) and p > n
    assert pow(z, n, p) == 1 and pow(z, q, p) != 1
    coeff = [1] + [pow(i, -1, p) for i in range(1, n+1)]
    out = []
    for i in range(n):
        t = pow(z, i, p)
        v = 0
        for c in reversed(coeff):
            v = (v*t+c) % p
        out.append(v)
    return out


def counts(q, p, z):
    n = q*q
    a = values(q, p, z)
    lower = list(range(q, n, q))
    upper = [i for i in range(1,n) if i % q]
    complex_hits = sum(a[i] == a[j] for i in lower for j in upper)
    real_hits = matched = 0
    for i in lower:
        if i > n-i:
            continue
        for j in upper:
            if j > n-j:
                continue
            x,u,y,v = a[i],a[-i],a[j],a[-j]
            gamma = (x*u-y*v) % p
            e = (x-y)*(x-v)*(u-y)*(u-v) % p
            ds = (x+u-y-v) % p
            assert e == (gamma**2 + ds*((x+u)*y*v-(y+v)*x*u)) % p
            real_hits += gamma == 0
            matched += gamma == 0 and e == 0
            if gamma == 0 and e == 0 and ds:
                assert x*u % p == 0 and y*v % p == 0
    return complex_hits,real_hits,matched,sum(a[i]==0 for i in lower),sum(a[i]==0 for i in upper)


def main():
    rows = [(5,151,148,1,0),(5,601,128,1,0),(7,491,42,1,0),
            (11,30493,30009,1,1),(17,6359,6222,1,1),
            (29,10093,4096,4,1),(29,33641,9880,1,1),(5,701,124,0,1)]
    for q,p,z,c,r in rows:
        actual = counts(q,p,z)
        assert actual == (c,r,0,0,0), (q,p,actual)
        print(q,p,actual)
    for a,b,c,d in product(range(12), repeat=4):
        assert sum(min(i,j) for i in (a,b) for j in (c,d)) >= min(a+b,c+d)
        assert min(a+d,c+b)+min(a+c,d+b) >= min(a+b,c+d)
    for x,u,y,v in product(range(7),repeat=4):
        B1,B2,S1,S2=x*u,y*v,x+u,y+v
        E=(x-y)*(x-v)*(u-y)*(u-v)
        assert E == (B1-B2)**2+(S1-S2)*(S1*B2-S2*B1)
        assert (x*v-y*u)*(x*y-v*u) == B2*S1**2-B1*S2**2
        if (B1-B2)%7 == E%7 == 0 and (S1-S2)%7 != 0:
            assert B1%7 == B2%7 == 0
    x,u,y,v = 1,2,6,42
    B1,B2,S1,S2 = x*u,y*v,x+u,y+v
    E = (x-y)*(x-v)*(u-y)*(u-v)
    P = (x*v-y*u)*(x*y-v*u)
    def val5(n):
        k=0
        while n%5==0:
            k+=1
            n//=5
        return k
    assert [val5(t) for t in (B1-B2,B1,S1-S2,E,P)] == [3,0,1,2,1]
    print('PASS: 8 actual rows, 20736 pairs of valuation inequalities, 2401 algebra cells, one synthetic depth cut')


if __name__ == '__main__':
    main()
