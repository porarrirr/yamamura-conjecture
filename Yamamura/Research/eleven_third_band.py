"""Exact third-band scalar and quotient-resultant checks (Python 3.13, NumPy).
Run: python3 Yamamura/Research/eleven_third_band.py
Optional: --tree-depth 10 (15 is much more expensive).
"""
import argparse
import sys
from functools import lru_cache
import numpy as np

p = 11
INV = np.array([0] + [pow(i, -1, p) for i in range(1,p)], dtype=np.int64)

@lru_cache(None)
def zeta(k):
    if k == 1:
        return 3
    z, m = zeta(k-1), p**(k-1)
    return next(z+i*m for i in range(p) if pow(z+i*m,5,p*m)==1)

@lru_cache(None)
def units(N,k,zbase=3):
    M = p**k
    z = zeta(k) if zbase == 3 else 1
    N %= 5*M if zbase == 3 else M
    powers = [pow(z,i,M) for i in range(5)]
    if N < 5000 or k >= 10:
        return sum(powers[j%5]*pow(j,-1,M) for j in range(1,N+1) if j%p)%M
    # Exact int64 modular Newton inverses, with products < (11^9)^2 < 2^63.
    powers = np.array(powers,dtype=np.int64)
    ans = 0
    for start in range(1,N+1,500000):
        j = np.arange(start,min(N+1,start+500000),dtype=np.int64)
        j = j[j%p != 0]
        u = INV[j%p]
        t = 1
        while t < k:
            u = (u*((2-(j%M)*u%M)%M))%M
            t *= 2
        ans = (ans+int(np.sum((u*powers[j%5])%M)))%M
    return ans

def eval_scaled(n,e,k,zbase=3):
    return (p**e+sum(p**i*units(n//p**(e-i),k-i,zbase)
                     for i in range(min(e+1,k))))%p**k

def vu(v):
    if v == 0:
        return None
    a = 0
    while v%p == 0:
        v //= p
        a += 1
    return a,v%p

def direct_eval(n,e,k,zbase=3):
    M = p**k
    z = zeta(k) if zbase == 3 else 1
    ans = p**e
    for j in range(1,n+1):
        u,i = j,0
        while u%p == 0:
            u //= p
            i += 1
        ans += p**(e-i)*pow(z,j,M)*pow(u,-1,M)
    return ans%M

def direct_norm(n,e,k):
    """Independent determinant of multiplication by A in (Z/11^k)[X]/G_n."""
    M = p**k
    assert M**2 < 2**63
    a = np.zeros(n,dtype=np.int64)
    a[0] = p**e%M
    for j in range(1,n+1):
        u,i = j,0
        while u%p == 0:
            u //= p
            i += 1
        a[j%n] = (int(a[j%n])+p**(e-i)*pow(u,-1,M))%M
    rows = []
    for j in range(n-1):
        b = np.roll(a,j)
        rows.append((b[:-1]-b[-1])%M)
    A = np.array(rows)
    v,unit = 0,1
    while len(A):
        hits = np.argwhere(A%p != 0)
        if not len(hits):
            if M == p:
                return None
            v += len(A)
            A //= p
            M //= p
            continue
        i,j = map(int,hits[0])
        if i:
            A[[0,i]] = A[[i,0]]
            unit = -unit
        if j:
            A[:,[0,j]] = A[:,[j,0]]
            unit = -unit
        x = int(A[0,0])
        unit = unit*x%p
        A = (A[1:,1:]-((A[1:,0]*pow(x,-1,M))%M)[:,None]*A[0,1:])%M
    return v,unit%p

def predicted_norm(n,e,k):
    d,a = n,0
    while d%p == 0:
        d //= p
        a += 1
    P = p**a
    t = vu(eval_scaled(n,e,k,1))
    assert t and t[0] == 1
    if d%5:
        C = pow(3,-(d-1),p)*d*((pow(3,d,p)-1)*pow(2,-1,p))%p
        return P-1,C
    t = vu(eval_scaled(n,e,k))
    if not t or (a and t[0]>e-a+1):
        return None
    s,u = t
    return P-1+P*s,(-d*d*pow(4,-1,p)*u)%p

def B(N,L,k):
    return sum(p**i*units(N//p**(L-1-i),k-i)
               for i in range(min(L,k)))%p**k

def tree(depth):
    expected = [1,2,3,5,10,15,15,16,8,7,6,6,3,2,2]
    nodes = [3]
    for L in range(1,depth+1):
        print('depth',L,'nodes',len(nodes),nodes,flush=True)
        if L <= len(expected):
            assert len(nodes) == expected[L-1]
        if L == 15:
            assert nodes == [1491005417799364,1491005417799369]
        if not nodes or L == depth:
            break
        new = []
        for n in nodes:
            b = B(n,L,L+1)
            assert b%p**L == 0
            for d in range(p):
                j = p*n+d
                if (b//p**L+units(j,1))%p == 0:
                    new.append(j)
        nodes = new

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--tree-depth',type=int,default=10)
    args = parser.parse_args()
    print(sys.version, 'NumPy',np.__version__)
    count = 0
    for e in (1,2,3):
        q = p**e
        for n in range(3*q,4*q,max(1,q//121)):
            for k in (1,2,3,4):
                for z in (1,3):
                    assert eval_scaled(n,e,k,z)==direct_eval(n,e,k,z),(n,e,k,z)
                    count += 1
    assert count == 2024
    print('direct scalar evaluations',count,flush=True)
    count = 0
    for e in (1,2):
        q = p**e
        for n in range(3*q,4*q):
            if n%4 != 1:
                continue
            expect = predicted_norm(n,e,4)
            if expect is None:
                continue
            got = direct_norm(n,e,4)
            assert expect == got,(n,expect,got)
            count += 1
    assert count == 33
    print('direct quotient determinants',count,flush=True)
    for e in (1,2,3):
        q = p**e
        row1 = [eval_scaled((33+r)*p**(e-1),e,2,1)//p for r in range(11)]
        row3 = [eval_scaled((33+r)*p**(e-1),e,2,3)//p for r in range(11)]
        assert row1 == [(u+(e==1))%p for u in [2,3,9,2,5,3,5,2,9,3,2]]
        assert row3 == [(u+(e==1))%p for u in [5,9,4,5,10,0,8,5,4,5,0]]
    for e in (2,3):
        for r,expected in [(5,[8,1,7,8,2,3,0,8,7,8,3]),
                           (10,[1,5,0,1,6,7,4,1,0,1,7])]:
            row = [eval_scaled((363+11*r+t)*p**(e-2),e,3)//p**2 for t in range(11)]
            assert row == [(u+(e==2))%p for u in expected]
    print('digit tables passed',flush=True)
    if args.tree_depth:
        tree(args.tree_depth)

if __name__ == '__main__':
    main()
