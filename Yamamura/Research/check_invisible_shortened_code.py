import math
import random
import sympy as S

def bit_count_compat(x):
    return bin(x).count("1")


def bareiss(m):
    a = [row[:] for row in m]
    den, sign = 1, 1
    for k in range(len(a)-1):
        if not a[k][k]:
            i = next((i for i in range(k+1, len(a)) if a[i][k]), None)
            if i is None:
                return 0
            a[k], a[i] = a[i], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                t = a[i][j]*pivot-a[i][k]*a[k][j]
                assert t % den == 0
                a[i][j] = t//den
            a[i][k] = 0
        den = pivot
    return sign*a[-1][-1]


def actual_norms(n):
    x = S.symbols('x')
    L = math.lcm(*range(1, n+1))
    A = S.Poly(L+sum((L//k)*x**k for k in range(1,n+1)), x)
    out = {}
    for d in S.divisors(n)[1:]:
        f = S.Poly(S.cyclotomic_poly(d,x),x)
        c = list(map(int,reversed(f.all_coeffs())))
        h = f.degree()
        def reduce(v):
            v = v[:] + [0]*max(0,h-len(v))
            for i in range(len(v)-1,h-1,-1):
                z = v[i]
                for j in range(h+1):
                    v[i-h+j] -= z*c[j]
            return v[:h]
        g = [0]*d
        g[0] = L
        for k in range(1,n+1):
            g[k%d] += L//k
        col = reduce(g)
        cols = []
        for _ in range(h):
            cols.append(col)
            col = reduce([0]+col)
        R = bareiss([list(row) for row in zip(*cols)])
        assert R > 0 and R == int(f.resultant(A.rem(f)))
        out[d] = R
    return out


def valuation_unit(a,p):
    v=0
    while a%p==0:
        a//=p
        v+=1
    return v, a%p


def local_square(a,B):
    assert a%2
    return a%8==1 and all(v%2==0 and pow(u,(p-1)//2,p)==1
        for p in S.primerange(3,B+1) for v,u in [valuation_unit(a,p)])


def griesmer(k,d):
    return sum((d+2**i-1)//2**i for i in range(k))


def capacity(T,H):
    P=1
    d=0
    for p in sorted(T,reverse=True):
        P*=p
        d+=1
        if P>=H:
            return max(k for k in range(len(T)+1) if griesmer(k,d)<=len(T))
    return 0


rng=random.Random(20261209)
for _ in range(2000):
    length=rng.randrange(1,13)
    C={0}
    for _ in range(rng.randrange(1,7)):
        v=rng.randrange(1<<length)
        C |= {w^v for w in C}
    k=len(C).bit_length()-1
    if k:
        d=min(bit_count_compat(v) for v in C if v)
        assert griesmer(k,d)<=length
    keep=rng.randrange(1<<length)
    C0={v for v in C if v&~keep==0}
    k0=len(C0).bit_length()-1
    assert k0>=k-(length-bit_count_compat(keep))
assert griesmer(3,5)==10 and math.ceil(7*5/4)==9

R=actual_norms(49)
assert all(local_square(v,7) for v in R.values())
assert math.gcd(R[7],R[49])==1
assert [[pow(R[d]%p,(p-1)//2,p) for d in (7,49)] for p in (19,23)]==[[1,18],[22,1]]
assert capacity([],64)==0 # rank 2 gives >=2 witnesses above 7
R=actual_norms(99)
a=math.prod(R[d] for d in (9,11,33)); b=math.prod(R[d] for d in (3,99))
assert local_square(a,7) and valuation_unit(a,11)==(0,8)
assert pow(8,5,11)==10
assert math.gcd(a,b)==19
assert capacity([19],64)==0 # rank 1, candidate count 1, but no invisible codeword fits
assert valuation_unit(a*b,13)[0]==1 # independent actual odd-total witness
print('PASS: 2000 finite code/shortening checks, 7 actual independent norms, n=49 and n=99')
