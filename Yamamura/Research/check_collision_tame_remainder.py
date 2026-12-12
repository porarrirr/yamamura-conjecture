#!/usr/bin/env python3
"""Fast actual below-degree tame collision products."""
from math import lcm
from time import monotonic

from flint import nmod_poly
from sympy import Poly, primerange
from check_collision_residual_frobenius import X, char, exact_trace, norm_depth, tame_unit


def power_sum(x,n,M,p):
    if n == 0:
        return nmod_poly([1],p), nmod_poly([],p)
    if n == 1:
        return x%M, nmod_poly([1],p)
    a,s = power_sum(x,n//2,M,p)
    u,r = a*a%M, (s+a*s)%M
    return (u*x%M,(r+u)%M) if n%2 else (u,r)


def residue(n,p):
    assert 2 < p <= n and n%p
    pe,b = 1,n
    while b >= p:
        b//=p
        pe*=p
    x = nmod_poly([0,1],p)
    P = nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    _,r = power_sum(x,n,P,p)
    T = P.gcd(r)
    K,e = divmod(P,T)
    assert not e
    R,e = divmod(r,T)
    assert not e and R
    h = n-1-T.degree()
    # Reciprocal root evaluation in the much smaller polynomial K.
    sign = (-1)**(h*K.degree())
    scalar = pow(int(K.leading_coefficient()),h-R.degree(),p)
    rest = sign*int(K.resultant(R))*scalar%p
    assert rest
    return pe,b,T,rest


def generic_small(n,p):
    pe,_,T,rest = residue(n,p)
    L = lcm(*range(1,n+1))
    A = Poly.from_list([L//j for j in range(n,0,-1)]+[L],X)
    G = Poly.from_list([1]*n,X)
    # Independent direct reductions with all of the original coefficients.
    original = G.set_modulus(p).gcd(A.set_modulus(p))
    t = T.degree()
    assert [int(a)%p for a in original.all_coeffs()] == [int(a) for a in reversed(T.coeffs())]
    r,evenunit = 0,1
    E = Poly(1,X,modulus=p)
    for h,_ in original.factor_list()[1]:
        d,b = norm_depth(A,G,h,p)
        if d%2:
            r+=h.degree()
        else:
            E*=h
            evenunit=evenunit*b%p
    discE = int(E.discriminant()) if E.degree() else 1
    discG = (-1)**((n-1)//2)*pow(n,n-2,p)
    d0 = (discG * pow((L//pe)*n,t,p) * (-1)**(t*(t-1)//2)
          * int(T(1)) * rest * discE * evenunit) % p
    for tw in (False,True):
        answer,det = exact_trace(n,A,tw,p)
        _,delta = tame_unit(det,p)
        oddT = original.exquo(E)
        angle = d0 if not tw else d0*n*pow(int(oddT.eval(1)),-1,p)
        assert answer == (1 if r==0 else char((-1)**(r*(r-1)//2)*angle*pow(delta,(r-1)%2,p),p))
    return t


def large_anchor():
    n,p = 7307**2,102299
    pe,b,T,R = residue(n,p)
    assert pe == p and b == 521
    assert list(map(int,T.coeffs())) == [17064,57586,1]
    assert (int(T(1)),R) == (74651,337)
    # Independently get both divided values with one Hensel step and
    # residue-class grouping of the actual p*F_n coefficients.
    units = []
    for x in (82597,64415):
        assert pow(x,n,p) == 1 and int(T(x)) == 0
        z = x + p*(-((pow(x,n,p*p)-1)//p)*pow(n*pow(x,n-1,p),-1,p)%p)
        assert pow(z,n,p*p) == 1
        mult = sum(pow(z,p*j,p*p)*pow(j,-1,p*p) for j in range(1,b+1))
        blocks = (pow(x,b,p)-1)*pow(x-1,-1,p)%p
        cutoff = n%p
        log = [0,0]
        cur = 1
        for j in range(1,p):
            cur=cur*x%p
            term=cur*pow(j,-1,p)%p
            log[0]=(log[0]+term)%p
            if j<=cutoff:
                log[1]=(log[1]+term)%p
        digit = (p+mult+p*(blocks*log[0]+pow(x,b,p)*log[1]))%(p*p)
        assert digit%p==0 and digit
        units.append(digit//p)
    # Reinsert Res(G/T,T) via G'(x)/T'(x); deg T and deg G/T are even.
    full_regular = R
    for x in (82597,64415):
        full_regular = full_regular*n*pow(x*(x-1)*int(T.derivative()(x)),-1,p)%p
    z = full_regular*units[0]*units[1]%p
    assert (units,full_regular,z) == ([93088,33108],11181,56322)
    assert char(z,p) == 1
    assert (char(R*int(T(1)),p),char(R,p)) == (-1,1)
    print(f"actual n={n}, p={p}: small degree {b}, T(1)={int(T(1))}, "
          f"deflated resultant {R}, square unit {z}, Hasse (-1,+1)")


if __name__ == "__main__":
    start = monotonic()
    count=positive=0
    for n in (9,15,21,25):
        for p in primerange(3,n):
            if n%p:
                positive+=int(generic_small(n,p)>0)
                count+=1
    assert positive
    print(f"exact trace comparisons at {count} tame smaller primes, {positive} with contact")
    large_anchor()
    print(f"Replay {monotonic()-start:.2f}s")
