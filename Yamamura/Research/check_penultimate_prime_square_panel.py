"""Exact finite panel, independent angular determinants, and adjacent control."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt, lcm
from flint import nmod_poly
from sympy import isprime


def det_mod(A,p):
    A=[row[:] for row in A]
    r=1
    for j in range(len(A)):
        i=next((l for l in range(j,len(A)) if A[l][j]%p),None)
        if i is None:
            return 0
        if i!=j:
            A[i],A[j]=A[j],A[i]
            r=-r
        a=A[j][j]%p
        r=r*a%p
        for i in range(j+1,len(A)):
            c=A[i][j]*pow(a,-1,p)%p
            for k in range(j+1,len(A)):
                A[i][k]=(A[i][k]-c*A[j][k])%p
    return r%p


def quotient_norm(B,Q,p):
    X=nmod_poly([0,1],p)
    columns=[]
    for _ in range(Q.degree()):
        columns.append([int(B[i]) for i in range(Q.degree())])
        B=(B*X)%Q
    return det_mod([list(r) for r in zip(*columns)],p)


def unit_rows(p,T,g):
    X=nmod_poly([0,1],p)
    b=p-2
    H=nmod_poly([0]+[b*pow(i,-1,p)%p for i in range(1,b+1)],p)
    Q=H//X
    assert X.pow_mod(T,Q).is_one() and T%(p-1)==0
    h,inv,_=(X-1).xgcd(Q)
    assert h.is_one()
    z={}
    group=defaultdict(Counter)
    for a in range(T):
        if gcd(a,T)>1:
            continue
        r=a*a%T
        if r not in z:
            F=((X.pow_mod(r,Q)-1)*inv)%Q
            v=int(Q.resultant(F))
            assert v==quotient_norm(F,Q,p) and v
            v=v*pow(b,1-r,p)%p
            z[r]=(-1 if pow(v,(p-1)//2,p)==p-1 else 1,v)
        group[a%g][z[r][0]]+=1
    return group,z


def strict_q3(n):
    u=1<<(n.bit_length()-1)
    return 3*u<=2*n and 4*n<7*u


def adjacent():
    p=313
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,p-2)],p)
    phi=nmod_poly([1,1,1],p)
    assert (H%phi).is_zero() and len(phi.factor()[1])==2
    for e in range(1,9):
        L=(p-3)*p**e
        U=(p-2)*p**e
        s=isqrt(L-1)+1
        s+=(3-s)%6
        for s in range(s,isqrt(U-1)+1,6):
            n=s*s
            if n%p and strict_q3(n):
                assert n%3==0
                return p,e,s,n
    raise AssertionError("expected actual strict-Q3 anchor")


def main():
    T1,T2=2400,885780
    g=gcd(T1,T2)
    G,Z=unit_rows(7,T1,g)
    H,W=unit_rows(11,T2,g)
    assert G.keys()==H.keys() and len(G)==16
    assert all(c[1]==c[-1]==20 for c in G.values())
    assert (len(Z),len(W))==(40,2916)
    table={(i,j):sum(G[r][i]*H[r][j] for r in G)
           for i in (-1,1) for j in (-1,1)}
    count=sum(table.values())
    assert count==7464960 and lcm(T1,T2)==35431200
    assert Fraction(count-table[1,1],count)==Fraction(485,648)
    n=113**2
    assert isprime(113) and strict_q3(n) and n//7**4==5 and n//11**3==9
    assert Z[n%T1]==(-1,6) and W[n%T2]==(-1,7)
    print("CRT joint sign counts",table,"covered",Fraction(485,648))
    print("adjacent split reciprocal singular control",adjacent())
    for p,e,q in [(31,2,167),(41,4,10513),(47,2,317),(53,4,20071),
                  (61,3,3677),(71,4,41879),(97,2,947)]:
        assert isprime(q) and strict_q3(q*q) and q*q//p**e==p-2
        x=nmod_poly([0,1],p)
        b=p-2
        H=nmod_poly([0]+[b*pow(i,-1,p)%p for i in range(1,b+1)],p)//x
        # A evaluated modulo H; H(1) is a unit, so the division is legitimate.
        h,u,_=(x-1).xgcd(H)
        assert h.is_one()
        S=((x.pow_mod(q*q,H)-1)*u)%H
        a=quotient_norm(S,H,p)*pow(b,1-q*q,p)%p
        assert pow(a,(p-1)//2,p)==p-1
    print("7 additional prime-square angular controls")


if __name__=="__main__":
    main()
