from math import comb, gcd
from sympy import Poly, GF, symbols, primerange, divisors, n_order

x = symbols('x')

def P(n,J,p):
    M=n//J
    return Poly(1+sum(pow(J*comb(J*h,J),-1,p)*x**h for h in range(1,M+1)),x,modulus=p)

def actual_fibres(n,J,p):
    M=n//J
    # Independent decomposition of Y F_n(X) by residues of X exponents modulo J.
    g=Poly(sum(x**h for h in range(M)),x,modulus=p)
    for r in range(J):
        # Y times the corresponding Laurent coefficient in the proof.
        if r==0:
            b=Poly(1+sum(pow(k,-1,p)*x**(k//J) for k in range(J,n+1,J)),x,modulus=p)
        else:
            b=Poly(sum(pow(k,-1,p)*x**(1+k//J) for k in range(r,n+1,J)),x,modulus=p)
        g=g.gcd(b)
        if g.degree()==0: break
    return g.monic()

def check(n,J,p):
    M=n//J
    poly=P(n,J,p)
    B=actual_fibres(n,J,p)
    b=B.degree()
    assert (J+1)*b<=M
    assert (poly % B**(J+1)).is_zero
    if M%(J+1)==1:
        t=(M-1)//(J+1)
        K=J*comb(n,J)
        g=gcd(M,p-1)
        auxiliary=Poly(x**g-pow(-K,g,p),x,modulus=p)
        if poly.gcd(auxiliary).degree()==0:
            assert b<t
            return 1,b>0
    return 0,b>0

if __name__=='__main__':
    count=filtered=active=0
    for n in [9,15,21,25,27,33,35,45,49,63,81,99,121]:
        for J in divisors(n):
            if n//J<3: continue
            for p in list(primerange(n+1,n+70))[:5]:
                a,b=check(n,J,p)
                count+=1; filtered+=a; active+=b
    n,J,p=49,1,67
    assert n_order(p,7)==n_order(p,49)==3
    assert gcd(n,p-1)==1
    assert P(n,J,p).eval(-n)%p==34
    assert actual_fibres(n,J,p).degree()==0
    # One order-seven and seven order-49 orbits fit the old 24-root capacity.
    assert 3*(1+7)==24 and (J+1)*24<=n
    # New bound <=23 roots, rounded down to <=21 by orbit size.
    print('PASS',count,'actual polynomial controls;',filtered,'non-saturation filters;',active,'nonempty fibre controls; n=49 p=67 strict capacity: 24 -> 21')
