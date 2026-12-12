#!/usr/bin/env python3
"""Exact arbitrary-rotation reflected multiplicity and strict split control."""
from itertools import combinations
from math import factorial, prod
from time import monotonic

from flint import nmod_poly
from sympy import isprime, primitive_root


def F(n,p,c):
    return nmod_poly([c]+[pow(j,-1,p) for j in range(1,n+1)],p)


def divided(n,p,c,A,anchor=None):
    """The forward divided difference, checking its full source derivative."""
    X=nmod_poly([0,1],p)
    U=nmod_poly([],p)
    D=nmod_poly([1],p)
    k=len(A)
    for a in A:
        inv=pow(prod(a-b for b in A if a!=b)%p,-1,p)
        R=F(n,p,c).compose(X*pow(a,-1,p))
        if anchor is not None:
            R-=int(R(anchor))  # artificial independent constant, not an actual shift
        U+=inv*(X-a)**(k-1)*R
        D*=X-a
    assert U.degree()==n
    source,remainder=divmod(X**n-1,D)
    assert not remainder
    deriv=U
    for _ in A:
        deriv=deriv.derivative()
    assert deriv==source*(factorial(k-1)%p)
    return U


def reflected(n,p,c,A,anchor=None):
    U=divided(n,p,c,A,anchor)
    other=None if anchor is None else pow(anchor,-1,p)
    Uinv=divided(n,p,c,[pow(a,-1,p) for a in A],other)
    # Reversal is padded to exact degree n before adding X^k.
    k=len(A)
    return U+pow(prod(A)%p,-1,p)*nmod_poly(
        [0]*k+[int(Uinv[i]) for i in range(n,-1,-1)],p)


def nth_roots(n,p):
    assert isprime(p) and (p-1)%n==0
    y=pow(int(primitive_root(p)),(p-1)//n,p)
    return [pow(y,i,p) for i in range(n)]


def multiplicity(P,h):
    k=0
    assert P
    while True:
        Q,R=divmod(P,h)
        if R:return k
        P=Q;k+=1


def strict_configuration():
    n,p=25,151
    roots=nth_roots(n,p)
    exps=set(range(9,17))
    assert exps=={(-i)%n for i in exps} and 0 not in exps
    assert 3*len(exps)<=n+1  # old global reciprocal-triple capacity
    assert len(exps)<=p-n  # old gap/trace capacity in the split case
    # If an intersection is nonempty, translate a common point to 0.
    # Every shift then lies in -exps, so this covers all shift sets.
    choices=sorted({(-i)%n for i in exps})
    maximum=0
    for k in range(1,len(choices)+1):
        for A in combinations(choices,k):
            C=set.intersection(*[{(x+a)%n for x in exps} for a in A])
            maximum=max(maximum,(k+1)*len(C))
    assert maximum==25
    new=len(exps & {(x+1)%n for x in exps})
    assert 4*new>n+2 and new==7
    assert len({roots[i] for i in exps})==8
    return maximum,new


def controls():
    count=hits=0
    # Mixed degrees, genuine constant and derivative-preserving shifts.
    for n in (5,7,9,15,21,25,27,49,63):
        ps=[p for k in range(2,70,2) if isprime(p:=k*n+1)][:5]
        for p in ps:
            X=nmod_poly([0,1],p)
            Z=nth_roots(n,p)
            U0=F(n,p,0)
            constants={1}
            for x in Z[1:]:
                if U0(x)==U0(pow(x,-1,p)):
                    constants.add((-int(U0(x)))%p)
            for c in sorted(constants):
                U=F(n,p,c)
                S={x for x in Z[1:] if U(x)==0 and U(pow(x,-1,p))==0}
                As=[tuple(Z[:k]) for k in range(1,min(n,7))]
                if S:
                    # Arrange the common point at 1; tests for k>=2 follow
                    # whenever at least two geometric reciprocal roots occur.
                    As += [tuple(pow(x,-1,p) for x in Y)
                           for k in range(1,min(len(S),5)+1)
                           for Y in combinations(sorted(S),k)]
                for A in As:
                    V=reflected(n,p,c,A)
                    count+=1
                    ys=set.intersection(*[{x*a%p for x in S} for a in A])
                    for y in ys:
                        assert multiplicity(V,X-y)==len(A)+2
                        hits+=1
    # An actual nonsplit reciprocal contact; k=1 is the ordinary
    # reciprocal completion, no shift of the constant.
    V=reflected(21,41,1,[1])
    assert multiplicity(V,nmod_poly([1,11,1],41))==3
    assert hits
    # Artificial separate row constants enforce the jets and stress-test
    # the formula for larger k; they do not describe one shifted F_n.
    stress=0
    for n,p in ((25,151),(49,197),(81,163)):
        Z=nth_roots(n,p)
        for k in range(1,11):
            A=Z[1:k+1]
            X=nmod_poly([0,1],p)
            for y in (Z[0],Z[-1]):
                V=reflected(n,p,1,A,y)
                assert multiplicity(V,X-y)==k+2
                stress+=1
    return count,hits,stress


if __name__ == "__main__":
    start=monotonic()
    count,hits,stress=controls()
    old,new=strict_configuration()
    print(f"{count} exact source/rotation checks; {hits} exact reflected multiplicity hits; {stress} artificial anchored jets")
    print(f"hypothetical split n=25, p=151: all old rotation budgets max {old}, "
          f"reflected two-shift count {new} requires 28>27")
    print("actual nonsplit n=21,p=41 has multiplicity three")
    print(f"Replay {monotonic()-start:.2f}s")
