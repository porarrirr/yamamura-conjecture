"""Exact conjugate-resultant gcd replay; requires SymPy 1.14.0."""
from math import lcm, gcd
from sympy import Poly, symbols
x=symbols('x')
SUBGROUPS={53:[(13,16)],61:[(3,47),(5,9)],101:[(5,95)]}
for m,subgroups in SUBGROUPS.items():
    L=lcm(*range(1,m+1))
    h=[L//m]+[L//k for k in range(1,m)]
    phi=Poly(sum(x**k for k in range(m)),x,domain='ZZ')
    f=Poly(sum(c*x**k for k,c in enumerate(h)),x,domain='ZZ').rem(phi)
    R=int(phi.resultant(f))
    assert R
    for ell,t in subgroups:
        assert t!=1 and pow(t,ell,m)==1
        ft=Poly(sum(c*x**((k*t)%m) for k,c in enumerate(h)),x,domain='ZZ').rem(phi)
        T=int(f.resultant(ft))
        assert gcd(R,T)==1
        print(m,ell,t,'gcd=1',flush=True)
