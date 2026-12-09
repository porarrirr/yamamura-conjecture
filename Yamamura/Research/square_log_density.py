"""Finite checks for the cyclotomic-prime log-density argument.

The proof is analytic; these checks are not a proof of the density limit.
Requires Python 3.13 and SymPy (tested with 1.14).
"""
from math import log, gcd
from sympy import isprime, Poly, Symbol

PAIRS = [(5, 11), (13, 2731), (17, 43691), (29, 59),
         (37, 25781083), (41, 83), (53, 107),
         (61, 768614336404564651), (73, 1795918038741070627),
         (89, 179), (97, 971)]

def chi(x, p):
    a = pow(x % p, (p-1)//2, p)
    return -1 if a == p-1 else a

def unit_from_order(t, c, h, r, p):
    a = pow(-2, (c*pow(t, 2*h, r)) % r, p)
    return (1-a)*pow(3, -1, p) % p

def normalized_unit(n, p):
    q = 1
    while q*p <= n:
        q *= p
    assert q > 1 and 2*q <= n < 3*q
    d = n
    while d % p == 0:
        d //= p
    return (1-pow(-2, d, p))*pow(3,-1,p) % p

def direct_resultant(n, p):
    # Construct A=q F_n modulo p by reducing each coefficient separately.
    # Compute full-degree G_n resultant by a generic polynomial routine.
    q = 1
    while q*p <= n:
        q *= p
    x = Symbol('x')
    a = [0]*(n+1)
    a[0] = q % p
    for k in range(1,n+1):
        d, v = k, 1
        while d % p == 0:
            d //= p
            v *= p
        a[k] = (q//v)*pow(d,-1,p) % p
    G = Poly.from_list([1]*n, x, modulus=p)
    A = Poly.from_list(a[::-1], x, modulus=p)
    return int(G.resultant(A)) % p

def main():
    checked = 0
    for r,p in PAIRS:
        assert isprime(r) and isprime(p) and r%4==1 and p%4==3
        assert ((1<<r)+1)//3 % p == 0
        assert pow(-2,r,p)==1 and (-2)%p!=1 and (p-1)%r==0
        for h in range(1,13):
            if (r-1)%(4*h):
                continue
            u = next(t for t in range(1,r) if pow(t,2*h,r)==r-1)
            for c in [1,5,9,13,21,25,33]:
                if gcd(c,p*r)!=1:
                    continue
                vals = [chi(c*unit_from_order(t,c,h,r,p),p) for t in range(r)]
                assert vals[0]==0
                assert vals.count(1)==vals.count(-1)==(r-1)//2
                for t in range(1,r):
                    assert vals[t]==-vals[(t*u)%r]
                    checked += 1
    full = zero = witness = 0
    for r,p in PAIRS:
        if p>1000:
            continue
        for t in range(3,53,2):
            n=t*t
            q=1
            while q*p<=n:
                q*=p
            if q==1 or not 2*q<=n<3*q:
                continue
            predicted=normalized_unit(n,p)
            assert predicted==unit_from_order(t,1,1,r,p)
            d=n
            while d%p==0:
                d//=p
            exact=predicted*pow(2, -(d-1), p)%p
            actual=direct_resultant(n,p)
            assert actual==exact, (n,p,actual,exact)
            full += 1
            zero += predicted==0
            witness += chi(predicted,p)==-1
    # Independent test for p dividing t, outside the feasible full degree.
    ramified=0
    for r,p in PAIRS:
        for h in (1,2):
            for c in (1,5,9,13,21):
                if c%(p*r)==0 or gcd(c,p*r)!=1:
                    continue
                for k in range(1,201,2):
                    t=p*k
                    n=c*t**(2*h)
                    q=1
                    while q*p<=n:
                        q*=p
                    if 2*q<=n<3*q:
                        assert normalized_unit(n,p)==unit_from_order(t,c,h,r,p)
                        ramified+=1
    mu = sum((r-1)/(2*r)*log(1.5)/log(p) for r,p in PAIRS)
    print(f'prime pairs={len(PAIRS)}, complementary residue checks={checked}')
    print(f'full-degree resultant checks={full}, singular={zero}, nonsquare={witness}')
    print(f'ramified order checks={ramified}, illustrative finite mean={mu:.8f}')

if __name__=='__main__':
    main()
