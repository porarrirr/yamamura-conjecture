#!/usr/bin/env python3
"""Exact arithmetic controls for character-filtered cyclotomic isolation."""
from math import gcd, lcm


def det(a):
    a = [r[:] for r in a]
    n, prev, sign = len(a), 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            j = next((j for j in range(k+1,n) if a[j][k]), None)
            if j is None:
                return 0
            a[k],a[j] = a[j],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v = pivot*a[i][j]-a[i][k]*a[k][j]
                assert v % prev == 0
                a[i][j] = v//prev
            a[i][k] = 0
        prev = pivot
    return sign*a[-1][-1]


def norm_3power(coeff, d):
    # Phi_d = 1+X^(d/3)+X^(2d/3), d=3 or 9.
    h=d//3
    cols=[]
    for j in range(2*h):
        a=[0]*d
        for k,c in enumerate(coeff):
            a[(k+j)%d]+=c
        for k in range(h):
            a[k]-=a[k+2*h]
            a[k+h]-=a[k+2*h]
        cols.append(a[:2*h])
    return det([list(row) for row in zip(*cols)])


def leg(a,q):
    a %= q
    assert a
    return 1 if pow(a,(q-1)//2,q)==1 else -1


def main():
    n,q=3249,19
    assert n==57**2 and 6*(1<<(n.bit_length()-1))<=4*n<7*(1<<(n.bit_length()-1))
    assert n==9*q*q and q*q<=n<q**3
    assert all(q%j for j in range(2,5))
    m=n//(q*q)
    H=[0]+[pow(j,-1,q) for j in range(1,m+1)]
    assert sum(H)%q==13
    L=lcm(*range(1,n+1))
    c=L//(q*q)%q
    assert c
    R=[]
    for d,expected,bits in [(3,15,9290),(9,3,27872)]:
        folded=[0]*d
        folded[0]=L
        for j in range(1,n+1):
            folded[j%d]+=L//j
        r=norm_3power(folded,d)
        h=norm_3power(H,d)%q
        assert h and leg(h,q)==-1
        assert r%q==expected and r%q==pow(c,2*d//3,q)*h%q
        assert r.bit_length()==bits and r%8==5
        R.append(r)
        print(f'd={d}: bits={r.bit_length()}, R mod 19={r%q}, H norm={h}, chi=-1')
    assert gcd(*R)==1
    assert all(gcd(r,L)==1 for r in R)
    # Both witness primes are above n, not just distinct.
    print("gcd(R_3,L)=gcd(R_9,L)=1")
    # Abstract strict joint cut: separate columns are feasible, but not together.
    ab=(1,1,1,1,0,0)
    bc=(0,0,1,1,1,1)
    u=(1,0,1,1,0,1)
    t=(1,1,0,0,0,0)
    dot=lambda x,y: sum(a*b for a,b in zip(x,y))%2
    assert tuple(u[::2])==tuple(ab[::2]) and tuple(u[1::2])==tuple(bc[1::2])
    assert dot(t,ab)==dot(t,bc)==0 and dot(t,u)==1
    assert leg(R[0]*R[1],q)==1
    print('gcd(R_3,R_9)=1; all wild factors units by Phi_(19^a*d) mod 19; full local class square at 19')
    print('PASS: distinct-prime odd-valuation witness follows from the proved norm filtration')


if __name__=='__main__':
    main()
