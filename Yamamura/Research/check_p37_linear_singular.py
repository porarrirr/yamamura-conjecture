"""Exact finite certificates for the p=37 linear singular band argument."""
from functools import lru_cache
from math import isqrt
import sympy as sp

P = 37
ROOTS = {9: (26,), 10: (16,), 13: (33, 34), 17: (34,), 19: (33,)}
# Nonempty sets of children of each zero prefix, through depth seven.
TREE = {
    (9,26): {(9,):(10,), (9,10):(5,17,23,34), (9,10,23):(10,),
             (9,10,23,10):(0,9), (9,10,23,10,0):(22,30)},
    (10,16): {(10,):(2,), (10,2):(3,), (10,2,3):(27,),
              (10,2,3,27):(31,)},
    (13,33): {(13,):(6,)},
    (13,34): {(13,):(8,), (13,8):(26,)},
    (17,34): {(17,):(4,24), (17,4):(3,), (17,24):(2,),
              (17,4,3):(32,), (17,24,2):(10,14), (17,4,3,32):(0,13,17),
              (17,24,2,10):(33,), (17,24,2,14):(26,),
              (17,4,3,32,0):(28,), (17,24,2,14,26):(9,),
              (17,4,3,32,0,28):(22,), (17,24,2,14,26,9):(31,)},
    (19,33): {(19,):(27,)},
}

@lru_cache(None)
def sums(r, t):
    mod = P**t
    z = pow(r, P**(t-1), mod)
    assert pow(z, 36, mod) == 1 and z % P == r
    return mod, z, mod*36, [0]

def harmonic(r, t, N):
    mod, z, period, a = sums(r, t)
    N %= period
    for j in range(len(a), N+1):
        a.append((a[-1] + (pow(z,j,mod)*pow(j,-1,mod) if j%P else 0)) % mod)
    return a[N]

def normalized(r, digits):
    k = len(digits)
    N = v = 0
    for l, b in enumerate(digits):
        N = N*P+b
        v += P**l*harmonic(r,k-l,N)
    return v % P**k

def xpow(x, k, f):
    a = sp.Poly(1,x,modulus=P)
    b = sp.Poly(x,x,modulus=P) % f
    while k:
        if k & 1:
            a = a*b % f
        b = b*b % f
        k //= 2
    return a

def check_factors():
    x = sp.Symbol('x')
    X = sp.Poly(x,x,modulus=P)
    count = 0
    for m, rs in ROOTS.items():
        H = sp.Poly(sum(pow(j,-1,P)*x**(j-1) for j in range(1,m+1)),x,modulus=P)
        c, fs = sp.factor_list(H)
        prod = sp.Poly(c,x,modulus=P)
        odd = []
        for f, a in fs:
            d = f.degree()
            prod *= f**a
            assert xpow(x,P**d,f) == X % f
            for q in sp.factorint(d):
                assert sp.gcd(xpow(x,P**(d//q),f)-X,f).degree() == 0
            o = P**d-1
            while o%2 == 0:
                o //= 2
            if xpow(x,o,f).is_one:
                assert d == 1
                odd.append(int(-f.nth(0))%P)
            count += 1
        assert prod == H
        assert set(odd)-{1} == set(rs)
        for r in rs:
            order = 3 if r == 26 else 9
            assert pow(r,order,P)==1 and pow(r,order//3,P)!=1
    return count

def check_trees():
    cells = 0
    leaves = {}
    for (m,r), expected in TREE.items():
        prefixes = [(m,)]
        assert normalized(r,(m,)) == 0
        for k in range(2,8):
            nxt = []
            for d in prefixes:
                cs = tuple(c for c in range(P) if normalized(r,(*d,c))==0)
                assert cs == expected.get(d,()), (m,r,d,cs)
                cells += P
                nxt.extend((*d,c) for c in cs)
            prefixes = nxt
            if not prefixes:
                break
        leaves[m,r] = prefixes
        sums.cache_clear()
    assert leaves[17,34] == [(17,4,3,32,0,28,22),(17,24,2,14,26,9,31)]
    assert all(not v for k,v in leaves.items() if k!=(17,34))
    return cells

def direct(n,e,r,k):
    mod=P**k
    z=pow(r,P**(k-1),mod)
    total=P**e
    for j in range(1,n+1):
        u=j; v=0
        while u%P==0:
            u//=P; v+=1
        if e-v<k:
            total += P**(e-v)*pow(z,j,mod)*pow(u,-1,mod)
    return total%mod

def digits(n,e,k):
    return tuple(n//P**(e-j)%P for j in range(k))

def find_square(lo,hi):
    s=isqrt(lo-1)+1
    s+=(3-s)%6
    for s in range(s,isqrt(hi-1)+1,6):
        if s%P:
            return s*s
    return None

def check_direct():
    count=0
    for m,rs in ROOTS.items():
        for e in (2,3):
            for b in (0,2,6,8,10,24,27,36):
                lo=(m*P+b)*P**(e-1)
                n=find_square(lo,lo+P**(e-1))
                if n is None:
                    continue
                for r in rs:
                    k=e
                    assert direct(n,e,r,k)==normalized(r,digits(n,e,k)), (n,r,k)
                    count+=1
    return count

def hard_examples():
    results=[]
    for m,b,e,n in [(9,0,7,854391494889),(10,0,7,949320897561),
                    (13,6,5,912825369),(17,0,8,59712200752689),
                    (19,0,7,1803716150625)]:
        s=isqrt(n); E=n.bit_length()-1
        assert s*s==n and s%6==3 and s%P
        assert 3*2**E<=2*n and 4*n<7*2**E
        assert digits(n,e,2)==(m,b)
        k=3 if m==13 else 2
        vals=[]
        for r in ROOTS[m]:
            a=normalized(r,digits(n,e,k))
            assert a
            v=0
            while a%P==0:
                a//=P; v+=1
            vals.append(v)
        assert sum(vals)%2==1
        results.append((n,vals))
    return results

if __name__=='__main__':
    print('SymPy',sp.__version__)
    print('irreducible factors:',check_factors())
    print('tree cells:',check_trees())
    print('direct evaluations:',check_direct())
    print('hard-quarter squares:',hard_examples())
