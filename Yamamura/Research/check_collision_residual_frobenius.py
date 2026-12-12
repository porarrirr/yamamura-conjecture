#!/usr/bin/env python3
"""Compare the residual-factor formula with independent exact trace forms."""
from math import lcm
from warnings import filterwarnings

from sympy import Poly, Symbol
from sympy.utilities.exceptions import SymPyDeprecationWarning

filterwarnings("ignore", category=SymPyDeprecationWarning)
X = Symbol("X")


def tame_unit(a,p):
    assert a
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v, a % p


def char(a,p):
    assert a % p
    return 1 if pow(int(a) % p, (p-1)//2, p) == 1 else -1


def hilbert(a,b,p):
    e,u = tame_unit(a,p)
    f,v = tame_unit(b,p)
    return char((-1 if e*f % 2 else 1) * pow(u,f%2,p) * pow(v,e%2,p), p)


def exact_trace(n, A, twisted, p):
    """Integer cyclic trace entries; fraction-free principal-minor replay."""
    a = [0]*n
    for (j,), v in A.terms():
        a[j % n] += int(v)
    if twisted:
        a = [v-a[i-1] for i,v in enumerate(a)]
    total = sum(a)
    m = n-1
    B = [[n*a[-(i+j)%n]-total for j in range(m)] for i in range(m)]
    prev = 1
    eps = 1
    for i in range(m):
        det = B[i][i]
        assert det
        eps *= hilbert(prev, -det, p)
        for j in range(i+1,m):
            for k in range(j,m):
                q,r = divmod(det*B[j][k]-B[i][j]*B[i][k],prev)
                assert not r
                B[j][k] = B[k][j] = q
        prev = det
    return eps, prev


def norm_depth(A,G,h,p):
    """Hensel lift one monic factor and read its leading normalized norm."""
    gm = G.set_modulus(p)
    other = gm.exquo(h)
    inverse = other.invert(h)
    H,J = h.set_domain("ZZ"),other.set_domain("ZZ")
    mod = p
    for k in range(1,10):
        R = A.rem(H)
        coeff = [int(x) for x in R.all_coeffs()]
        nonzero = [tame_unit(x,p)[0] for x in coeff if x]
        if nonzero and (depth := min(nonzero)) < k:
            H0 = Poly.from_list([x//p**depth for x in coeff],X,modulus=p)
            unit = int(h.resultant(H0)) % p
            assert unit
            return depth,unit
        remainder = G-H*J
        coeff = list(map(int,remainder.all_coeffs()))
        assert all(x%mod == 0 for x in coeff)
        E = Poly.from_list([x//mod for x in coeff],X,modulus=p)
        dH = (E*inverse).rem(h)
        dJ = (E-dH*other).exquo(h)
        H += mod*dH.set_domain("ZZ")
        J += mod*dJ.set_domain("ZZ")
        mod *= p
    raise ArithmeticError("depth exceeds bounded controls")


def contact_data(n,p,constant):
    assert p>n and n%2 == 1
    L = lcm(*range(1,n+1))
    A = Poly.from_list([L//j for j in range(n,0,-1)] + [L*constant], X)
    G = Poly.from_list([1]*n,X)
    T = G.set_modulus(p).gcd(A.set_modulus(p))
    f = A.set_modulus(p).exquo(T**2)
    assert f.gcd(f.diff()).degree() == 0
    J = Poly(1,X,modulus=p)
    even_unit = 1
    depths = []
    for h, multiplicity in T.factor_list()[1]:
        assert multiplicity == 1
        e,b = norm_depth(A,G,h,p)
        assert e
        depths.append((h.degree(),e))
        if e % 2:
            J *= h
        else:
            even_unit = (even_unit*b)%p
    return L,A,T,f,J,even_unit,depths


def check(n,p,constant,name):
    L,A,T,f,J,even_unit,depths = contact_data(n,p,constant)
    r,t = J.degree(),T.degree()
    Jdisc = int(J.discriminant()) if J.degree() else 1
    d0 = (pow(2*n*L,t,p)*Jdisc*
          int(T.eval(1))*int(f.discriminant())*even_unit)%p
    compare = []
    for twisted in (False,True):
        exact, det = exact_trace(n,A,twisted,p)
        v,delta = tame_unit(det,p)
        assert v%2 == r%2
        angle = d0 if not twisted else d0*n*pow(int(J.eval(1)),-1,p)
        predicted = 1 if r == 0 else char(
            (-1)**(r*(r-1)//2)*angle*pow(delta,(r-1)%2,p),p)
        assert predicted == exact
        compare.append((v,delta,exact))
    print(name,n,p,"constant",constant,"degree/depth",depths,
          "valuation/unit/Hasse",compare,flush=True)
    return depths,compare


if __name__ == "__main__":
    check(21,41,1,"actual nonsplit control, odd nonsquare degree")
    assert char(21,31) == -1 and char(-7,13) == -1
    check(21,31,1,"actual nonsquare derivative discriminant")
    check(7,13,9,"synthetic nonsplit factor and nonsquare derivative discriminant")
    a = check(25,31,1,"actual double contact")
    assert len(a[0]) == 2
    for p in (4572551,19970551,343274051):
        a = check(25,p,1,"actual isolated contact")
        assert a[0] == [(1,1)]
    found = False
    for digit in range(1,31):
        const = 1+31*digit
        *_,depths = contact_data(25,31,const)
        if sum(e%2==0 for _,e in depths) == 1:
            check(25,31,const,"derivative-preserving synthetic even-depth correction")
            found = True
            break
    assert found
