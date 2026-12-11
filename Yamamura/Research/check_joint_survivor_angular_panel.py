"""Exact three-prime angular panel with independent finite-field determinants."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt, lcm
from flint import nmod_poly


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


def unit_rows(p,b,T,g):
    X=nmod_poly([0,1],p)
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



def main():
    T=(2400,885780,28560)
    L=lcm(*T)
    keys=tuple(gcd(T[i],lcm(*(T[j] for j in range(3) if i!=j))) for i in range(3))
    assert (L,keys)==(602330400,(240,420,1680))
    panels=[unit_rows(p,b,t,g) for (p,b),t,g in zip(((7,5),(11,9),(13,5)),T,keys)]
    (G,Z),(H,W),(J,V)=panels
    assert (len(G),len(H),len(J))==(64,96,384)
    assert (len(Z),len(W),len(V))==(40,2916,96)
    assert Counter(c[-1] for c in J.values())=={6:128,8:192,12:64}
    hist=Counter((G[r%240][-1],H[r%420][-1],c[-1]) for r,c in J.items())
    assert hist=={(a,b,c):h for a in (4,6) for b in (920,1012)
                  for c,h in ((6,32),(8,48),(12,16))}
    table=Counter()
    for r,C in J.items():
        for i in (-1,1):
            for j in (-1,1):
                for k in (-1,1):
                    table[i,j,k]+=G[r%240][i]*H[r%420][j]*C[k]
    assert all(table[i,j,k]==(14837760 if j==-1 else 15022080) for i,j,k in table)
    total=sum(table.values())
    assert total==119439360
    assert Fraction(total-table[1,1,1],total)==Fraction(1133,1296)
    assert Fraction(table[1,1,-1],table[1,1,-1]+table[1,1,1])==Fraction(1,2)
    assert max(5*7**4,9*11**3,5*13**3,3*2**12)<12600<12900
    assert 12900<min(6*7**4,10*11**3,6*13**3,7*2**11)
    seed=240357480977733541556286116101042456235981681325764126171156296281111549120084124002034606994062769
    for q,sign in ((seed,1),(seed+38,-1)):
        n=q*q
        assert gcd(q,L)==1 and strict_q3(n) and n.bit_length()-1==653
        assert (n//7**232,n//11**188,n//13**176)==(5,9,5)
        assert tuple(rows[n%t][0] for rows,t in zip((Z,W,V),T))==(1,1,sign)
    print("joint angular sign counts:", sorted(table.items()))
    print("coverage 1133/1296; p=13 detects half of the old survivors")
    print("both large square-degree controls passed (root primality not assumed)")


if __name__=="__main__":
    main()
