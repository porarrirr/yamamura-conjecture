"""Exact checks of reciprocal square-root gap and primitive support.
Python 3.13.5, SymPy 1.14.0; no factorization of huge cyclotomic values.
"""
from fractions import Fraction
from math import gcd, isqrt
from sympy import divisors, factorint, isprime, mobius, totient


def cyclo_value(r, x):
    num = den = 1
    for j in divisors(r):
        mu = int(mobius(r // j))
        if mu == 1:
            num *= x**j + 1
        elif mu == -1:
            den *= x**j + 1
    assert num % den == 0
    return num // den


def v2(n):
    assert n
    return (abs(n) & -abs(n)).bit_length() - 1


def check_gap(r, k):
    # Rebuild P via exact formal power series of the Mobius product.
    d = int(totient(r)) // 2
    p = [1] + [0] * (2*d)
    for j in divisors(r):
        mu = int(mobius(r//j))
        if mu == 1:
            for i in range(2*d, j-1, -1):
                p[i] += p[i-j]
        elif mu == -1:
            for i in range(j, 2*d+1):
                p[i] -= p[i-j]
    assert p == p[::-1] and abs(p[1]) == 1
    a = [Fraction(1)]
    for i in range(1, d+1):
        a.append((Fraction(p[i]) - sum(a[j]*a[i-j] for j in range(1,i)))/2)
    B = 2*d - d.bit_count()
    assert a[-1].denominator == 2**B
    x = 1 << k
    S = sum(c*x**(d-i) for i,c in enumerate(a))
    assert S.denominator == 2**B
    V = cyclo_value(r, x)
    assert V == sum(c*x**i for i,c in enumerate(p))
    delta = Fraction(1, 2**B)
    assert S > delta and (S-delta)**2 < V < (S+delta)**2
    assert isqrt(V)**2 != V
    return V


def exceptional(s):
    for p,a in factorint(s).items():
        p,a = int(p),int(a)
        t = s//p**a
        if pow(2,t*t,p) != p-1:
            continue
        if any(pow(2,2*t*t//q,p)==1 for q in factorint(t)):
            continue
        yield p


def main():
    checked = 0
    cs = []
    for s in range(3,152,2):
        fs = factorint(s)
        r = 1
        for p in fs:
            r *= int(p)
        k = s*s//r
        assert k >= r
        V = check_gap(r,k)
        checked += 1
        if len(fs)>1:
            q = min(fs)
            M = r//q
            assert 2*(2**len(fs)) <= M+q
            # independent second input (not necessarily a square seed)
            check_gap(r,r+1)
        E = list(exceptional(s))
        assert len(E)<=1
        W = V
        for p in E:
            assert W%p==0 and W%(p*p)!=0
            W//=p
        assert all(V%p!=0 for p in fs if p not in E)
        if not E or E[0]%8 != 1:
            assert isqrt(W)**2!=W
            for u,C in cs:
                assert gcd(W,C)==1, (s,u)
            cs.append((s, ((1<<(s*s))+1)//3))
    # Actual nonprimitive prime in the excluded class (not a counterexample
    # to the desired nonsquareness or private-prime conclusion).
    t,p = 9,135433
    s=t*p
    assert isprime(p) and p%8==1 and list(exceptional(s))==[p]
    print(f'{checked} exact square-root gaps; {len(cs)} triangular rank rows; {len(cs)*(len(cs)-1)//2} gcd checks')
    print(f'nonprimitive exceptional class: s={s}, p={p}, ord_p(2)={2*t*t}')


if __name__ == '__main__':
    main()
