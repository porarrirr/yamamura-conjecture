"""Exact finite checks for the safe-prime multiplier parity reduction.
Run: python3 Yamamura/Research/check_safe_prime_multiplier.py [bound]
Requires SymPy; default bound 100000000. All residue computations exact.
"""
import math
import sys
import sympy as s

X = s.Symbol('x')


def base(m):
    L = math.lcm(*range(1, m + 1))
    H = sum((L // i) * X**i for i in range(1, m + 1))
    G = sum(X**i for i in range(m))
    return L, H, G, int(H.subs(X, 1)), int(s.resultant(G, H, X))


def val_unit(x, p):
    assert x != 0
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v, x % p


def prime_trial(p):
    return p >= 2 and all(p % i for i in range(2, math.isqrt(p) + 1))


def local(n, p):
    assert 3 <= p <= n and n % p
    q = 1
    while q * p <= n:
        q *= p
    b = n // q
    H = s.Poly(sum(pow(i, -1, p) * X**i for i in range(1, b+1)), X, modulus=p).monic()
    z = s.Poly(X, X, modulus=p) % H
    one = s.Poly(1, X, modulus=p) % H

    def geo(k):
        if k == 0:
            return one, s.Poly(0, X, modulus=p)
        a, g = geo(k // 2)
        a2 = a*a % H
        g2 = (g+a*g) % H
        return (a2*z % H, (g2+a2) % H) if k % 2 else (a2, g2)

    _, g = geo(n)
    u = n * int(H.resultant(g)) % p
    return b, u


def sieve_odd(bound):
    a = bytearray(b'\1') * ((bound+1)//2)
    a[0] = 0
    for p in range(3, math.isqrt(bound)+1, 2):
        if a[p//2]:
            start = p*p//2
            a[start::p] = b'\0' * ((len(a)-1-start)//p+1)
    return a


DATA = {
    23: {
        'Y': {3: 2, 5: 1, 761: 1, 583859: 1},
        'known': [95819],
        'local': [(3,7,1,6), (7,3,1,2), (11,5,2,3), (19,3,1,2), (23,29,18,12), (95819,5,1,2)],
        'norm': [(95819,0,1,74942,1), (95819,1,1,10968,-1)],
    },
    47: {
        'Y': {7: 1, 911: 1, 2621: 1, 47137: 1, 2493837527: 1},
        'known': [283, 941, 3761, 258407, 292408621],
        'local': [(3,7,2,3), (7,3,1,2), (11,7,1,6), (19,3,1,2), (23,11,8,7), (31,3,1,2), (43,7,5,5), (47,17,7,5), (283,7,5,6), (258407,7,2,3)],
        'norm': [(283,0,1,92,1), (283,1,1,5,-1), (258407,0,1,80532,-1), (258407,1,1,48752,1)],
    },
}


def main(bound):
    assert bound >= 47
    sieve = sieve_odd(bound)
    for m, data in DATA.items():
        assert prime_trial(m) and prime_trial((m-1)//2)
        L, H, G, Y, P = base(m)
        assert Y == math.prod(p**v for p,v in data['Y'].items())
        for p,v in data['Y'].items():
            assert prime_trial(p)
            if p>m and p%4==3:
                assert v==1
                c=(Y//p)*pow(L,-1,p)%p
                assert c not in (0,p-1)
                print('identity',m,p,c)
        C=P
        for p in data['known']:
            assert prime_trial(p) and C%p==0
            while C%p==0: C//=p
        assert C>1
        print('residual',m,'digits',len(str(C)))
        # For m=3 mod4, p=1 mod m and p=3 mod4 iff p=2m+1 mod 4m.
        tested=0
        for p in range(2*m+1,bound+1,4*m):
            if not sieve[p//2]: continue
            tested+=1
            assert C%p, (m,p)
        print('eligible primes tested',m,tested,'bound',bound)
        for q,p,b,u in data['local']:
            assert prime_trial(q) and prime_trial(p)
            assert local(m*q,p)==(b,u)
            assert pow(u,(p-1)//2,p)==p-1
        for p,delta,v,u,chi in data['norm']:
            B=H+delta*p*L
            T=int(s.resultant(G,B,X))
            a,z=val_unit(T,p)
            r=s.gcd(s.Poly(G,X,modulus=p),s.Poly(B,X,modulus=p)).degree()
            assert a==r==v and m*z%p==u
            assert pow(u,(p-1)//2,p)==chi%p
            print('singular norm',m,p,delta,a,u,chi)
        # Independent finite-field check of the maximal odd-orbit exclusion.
        count=0
        for p in s.primerange(m+1,5000):
            p=int(p)
            if p%4==3 and s.n_order(p,m)==(m-1)//2:
                assert s.gcd(s.Poly(H,X,modulus=p),s.Poly(G,X,modulus=p)).degree()==0
                count+=1
        print('maximal odd-orbit controls',m,count)
    # Direct full-degree integer norm parity controls (independent of the compressed formula).
    count=0
    for m in (3,7,11,23):
        for p in s.primerange(m+1, min(100,160//m+1)):
            p=int(p)
            if p*m%4!=1 or p%m==1: continue
            L,H,G,Y,P=base(m)
            B=Y+p*L
            if val_unit(B,p)[0]>1: continue
            n=m*p
            Ln=math.lcm(*range(1,n+1))
            A=Ln+sum((Ln//k)*X**k for k in range(1,n+1))
            Gn=sum(X**k for k in range(n))
            T=int(s.resultant(Gn,A,X))
            assert val_unit(T,p)[0]%2==0
            count+=1
    print('direct full-degree parity controls',count)


if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 100_000_000)
