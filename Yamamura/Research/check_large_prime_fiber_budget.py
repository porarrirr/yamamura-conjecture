"""Exact finite controls for the large-prime full-fiber multiplicity proof.
Not a search for new Yamamura degrees. Requires Python 3 and SymPy.
"""
from math import gcd, prod
from sympy import Poly, Symbol, divisors, factorint, isprime, n_order, nextprime

Y = Symbol('Y')

def poly(a, p):
    return Poly.from_list(list(reversed(a)), Y, modulus=p)

def check(n, L, p):
    assert n % L == 0 and 1 < L <= n < p and isprime(p)
    M = n // L
    Q = poly([1]*M, p)
    C = poly([pow(prod(range(L*h+1, L*h+L)) % p, -1, p)
              for h in range(M)], p)
    H = Q
    for r in range(1, L):
        B = poly([pow(L*h+r, -1, p) for h in range(M)], p)
        H = H.gcd(B)
    # Independently compute the roots of multiplicity at least L in C.
    D = Q
    derivative = C
    for j in range(L):
        D = D.gcd(derivative)
        derivative = derivative.diff()
    assert H == D and H.gcd(derivative).degree() == 0
    assert L * H.degree() <= M-1
    # Include the independent constant-row equation for actual F_n.
    B0 = poly([1]+[pow(L*h, -1, p) for h in range(1,M+1)],p)
    actual = H.gcd(B0)
    assert actual.degree() <= H.degree()
    return H.degree(), actual.degree()

def conductor_data(d,p):
    rad=prod(factorint(d))
    f=int(n_order(p,rad))
    g=gcd(d,pow(p,f,d)-1)
    L=d//g
    assert int(n_order(p,d)) == L*f and int(n_order(p,g)) == f
    return f,L,g

def hard(n):
    Q=1<<(n.bit_length()-1)
    return 6*Q <= 4*n < 7*Q

def main():
    tests=positive=actual_positive=0
    for n in range(3,100,2):
        for L in divisors(n):
            if L==1: continue
            p=int(nextprime(n))
            for _ in range(4):
                h,a=check(n,L,p)
                tests+=1; positive+=bool(h); actual_positive+=bool(a)
                p=int(nextprime(p))
    # Strict individual-support exclusion beyond #167.
    n,p=3249,3253
    assert hard(n) and isprime(p) and p>n
    f,L,g=conductor_data(n,p); M=n//L
    assert (f,L,g,M)==(9,19,171,171)
    assert M>=max(L+1,L+f-1) and L*f>M-1
    h,a=check(n,L,p)
    assert h<f
    # Aggregate exclusion: each order separately passes even the new budget;
    # simultaneous occurrence is impossible since projected orders differ.
    n,p=55225,55351
    assert hard(n) and isprime(p) and p>n
    f1,L1,g1=conductor_data(2209,p)
    f2,L2,g2=conductor_data(n,p)
    assert (f1,L1,g1,f2,L2,g2)==(23,47,47,23,47,1175)
    M=n//L1; budget=(M-1)//L1
    assert f1<=budget and f2<=budget and f1+f2>budget and g1!=g2
    # This is arithmetic eligibility, not a claim either prime divides a norm.
    print(f'{tests} exact row/derivative gcd controls; {positive} nonempty nonzero-row cases; {actual_positive} nonempty actual fibers')
    print('strict individual exclusion: n=3249, p=3253, f=9, L=19, budget=8; actual row gcd degree',h)
    print('strict aggregate exclusion: n=55225, p=55351, L=47, 23+23>24')

if __name__=='__main__': main()
