"""Exact certificates for fixed-prime multiplier singular norm support."""
from math import gcd, lcm, isqrt
from sympy import Poly, symbols, primerange

X = symbols('X')
MS = (17, 19, 23, 29, 31)
Y_FACTORS = {
    17: (37, 1138979),
    19: (3, 37, 7440427),
    23: (3, 3, 5, 761, 583859),
    29: (43, 43, 4990290163),
    31: (109, 2667653736673),
}

def strip_small(n, m):
    for p in primerange(2, m+1):
        while n % p == 0:
            n //= p
    return n

def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def norm_audit(m):
    L = lcm(*range(1, m+1))
    G = Poly(sum(X**i for i in range(m)), X)
    H = Poly(sum((L//k)*X**k for k in range(1,m+1)), X).rem(G)
    N = abs(int(G.resultant(H)))
    assert N
    exceptions = {}
    for r in range(2,m):
        B = Poly(sum((L//k)*X**((k*r)%m) for k in range(1,m+1)), X).rem(G)
        g = N
        for t in (1,2,3):
            g = gcd(g, abs(int(G.resultant(H+t*B))))
        g = strip_small(g,m)
        if g != 1:
            exceptions[r] = g
    assert exceptions == ({28: 59**2} if m == 29 else {}), (m,exceptions)
    Y = sum(L//k for k in range(1,m+1))
    product = 1
    for q in Y_FACTORS[m]:
        assert trial_prime(q), q
        product *= q
    assert product == Y
    return len(str(N)), exceptions

def residue(n,p):
    if n % p == 0 or p > n:
        return None
    pe = p
    while pe*p <= n:
        pe *= p
    b = n//pe
    H = Poly(sum(pow(k,-1,p)*X**k for k in range(1,b+1)),X,modulus=p).monic()
    one = Poly(1,X,modulus=p)
    z = Poly(X,X,modulus=p).rem(H)
    # P=x^j, S=1+...+x^(j-1); binary concatenation.
    P,S = one,Poly(0,X,modulus=p)
    for bit in bin(n)[2:]:
        S = (S+P*S).rem(H)
        P = (P*P).rem(H)
        if bit == '1':
            S = (S+P).rem(H)
            P = (P*z).rem(H)
    return b, int(n*H.resultant(S)) % p

def find_witness(n):
    for p in primerange(3,min(n+1,1000)):
        bval = residue(n,p)
        if bval is not None:
            b,v = bval
            if pow(v,(p-1)//2,p)==p-1:
                return p,b,v
    raise AssertionError(n)

def main():
    cells=0
    for m in MS:
        digits,ex = norm_audit(m)
        cells += m-2
        print('norm',m,digits,ex)
        qs = sorted(set(primerange(2,m+1)) | set(Y_FACTORS[m]))
        for q in qs:
            if q == 2 or m*q % 4 != 1:
                continue
            print('witness',m,q,*find_witness(m*q))
    print('common norm cells:',cells)

if __name__ == '__main__':
    main()
