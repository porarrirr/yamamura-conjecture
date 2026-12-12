#!/usr/bin/env python3
"""Full split maximal-ratio collision for a derivative-preserving deformation."""
from math import gcd, lcm
from time import monotonic

from flint import fmpz_mat, fmpz_poly, nmod_poly
from sympy import isprime, n_order
from sympy.ntheory.modular import crt


def char(a,p):
    assert a%p
    return 1 if pow(int(a)%p,(p-1)//2,p)==1 else -1


def horner(arr,z,m):
    a=0
    for b in reversed(arr):
        a=(a*z+int(b))%m
    return a


def scalar_pencil(n,L):
    coeff=[L]+[L//j for j in range(1,n+1)]
    coeff[0]+=coeff.pop()
    tail=coeff.pop()
    a=[tail-x for x in coeff]
    rows=[]
    for _ in a:
        rows.append(a)
        a=[-a[-1]]+[v-a[-1] for v in a[:-1]]
    return fmpz_mat(rows).charpoly()


if __name__=="__main__":
    start=monotonic()
    n,p,c0=49,883,3807
    x,y=865,782
    assert isprime(p) and p%n==1
    assert n_order(x,p)==n_order(y,p)==n and x*y%p!=1
    assert n_order(x*pow(y,-1,p)%p,p)==n
    L=lcm(*range(1,n+1))
    P=scalar_pencil(n,L)
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    G=fmpz_poly([1]*n)
    assert int(P[0])==int(G.resultant(A)) and gcd(int(P[0]),int(P[1]))==1
    D=abs(int(P.resultant(P.derivative())))
    base=D
    for q in (2,p):
        while base%q==0:
            base//=q
    c,period=map(int,crt([8*base,p*p],[1,c0],check=True))
    assert c>1 and c%8==1 and c%(p*p)==c0
    shift=L*(c-1)
    collision=gcd(D,horner(P.coeffs(),shift,D),horner(P.derivative().coeffs(),shift,D))
    assert collision%p==0
    cstrip=collision
    while cstrip%p==0:
        cstrip//=p
    assert cstrip==1
    # The sole degree prime p=7 is first band and has no contact.
    assert L%7==0 and (L//n)%7
    F=nmod_poly([L*c0]+[L//j for j in range(1,n+1)],p)
    S=nmod_poly([1]*n,p)
    J=S.gcd(F)
    X=nmod_poly([0,1],p)
    assert J==(X-x)*(X-y)
    reg=int((S//J).resultant(F))%p
    digits=[]
    for z in (x,y):
        z0=pow(z,p,p*p)
        assert pow(z0,n,p*p)==1
        value=horner([L*c0]+[L//j for j in range(1,n+1)],z0,p*p)
        assert value and value%p==0
        digits.append(value//p)
    full=reg*digits[0]*digits[1]%p
    assert (reg,digits,full)==(865,[204,762],163)
    assert char(full,p)==1
    assert (char(-digits[0]*digits[1],p),char(-digits[0]*digits[1]*int(J(1)),p))==(-1,1)
    # At p=19 the band-two normalized resultant is a nonsquare, independent
    # of any integral constant. This preserves a rational nonsquare globally.
    q=19
    H=nmod_poly([0,1,pow(2,-1,q)],q)
    witness=int(nmod_poly([1]*n,q).resultant(H))%q
    assert char(witness,q)==-1
    print(f"support {{{p}}}, exact collision gcd {collision}, same primitive level {n}, "
          f"ratio order {n}, square unit {full}, Hasse (-1,+1)")
    print(f"19-adic class {witness} remains nonsquare; shift {c.bit_length()} bits, "
          f"period {period.bit_length()} bits, pencil discriminant {D.bit_length()} bits")
    print(f"Replay {monotonic()-start:.2f}s")
