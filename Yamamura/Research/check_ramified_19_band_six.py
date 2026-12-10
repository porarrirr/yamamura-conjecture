#!/usr/bin/env python3
"""Exact two-digit 19-adic Band 6 data, plus independent degree-four determinants."""
from flint import fmpz_poly, nmod_poly
from itertools import permutations

P=19
X=nmod_poly([0,1],P)
G=nmod_poly([1,15,1],P)
C=nmod_poly([6,8,9,1],P)
PHI=nmod_poly([1]*5,P)
T=[11,9,16,1,4,1,11,16,1,13,3,15,10,4,11,3,10,3,10]


def determinant(A):
    ans=0
    for s in permutations(range(len(A))):
        v=(-1)**sum(s[i]>s[j] for i in range(len(A)) for j in range(i+1,len(A)))
        for i in range(len(A)):
            v*=A[i][s[i]]
        ans+=v
    return ans


def norm_five(first_two):
    mod=P**3
    coef=[0]*5
    for k in range(1,first_two+1):
        c=P*pow(k,-1,mod) if k%P else pow(k//P,-1,mod)
        coef[k%5]=(coef[k%5]+c)%mod
    cycl=fmpz_poly([1]*5)
    A=fmpz_poly(coef)
    dx=fmpz_poly([0,1])
    cols=[]
    for _ in range(4):
        A=A%cycl
        cols.append([int(A[i]) for i in range(4)])
        A*=dx
    a=determinant(cols)%mod
    assert a==int(cycl.resultant(fmpz_poly(coef)))%mod
    assert a and a%P**2==0
    return a//P**2


def char(a):
    return pow(a%P,(P-1)//2,P)


def main():
    H=nmod_poly([0]+[pow(k,-1,P) for k in range(1,7)],P)
    assert H==16*X*G*C and H(1)==11
    assert PHI%G==0 and all(G(i)!=0 and C(i)!=0 for i in range(P))
    assert X.pow_mod(6858,C)==1
    assert all(X.pow_mod(6858//r,C)!=1 for r in (2,3,127))
    assert 6858==2*27*127
    assert all(127%r for r in range(2,12))
    assert int(C.resultant(PHI))==3
    d,I,_=(X-1).xgcd(C)
    assert d==1 and ((X-1)*I)%C==1
    actual=[norm_five(u) for u in range(114,133)]
    assert actual==T
    print("normalized Phi5 units for u=114..132:",actual)
    examples=[]
    for s in (16915,16945):
        m=s*s;n=(P*s)**2
        assert s%2 and s%5==0 and s%P and s%3
        e=0
        while P**(e+1)<=m:e+=1
        u=m//P**(e-1)
        assert e==6 and u==115
        z=1<<(n.bit_length()-1)
        assert 6*z<=4*n<7*z
        F=((X.pow_mod(m,C)-1)*I)%C
        a=int(C.resultant(F))
        v=2-(e+2)*(n-1)+2*P**2
        unit=(T[u-114]*a*pow(3,-1,P))%P
        examples.append((m%6858,a,unit,char(unit)))
        print(f"n={n}, tame m mod 6858={m%6858}, 19-adic valuation={v}, "
              f"unit character={char(unit)}")
    assert examples==[(1465,4,12,18),(2281,15,7,1)]


if __name__=="__main__":
    main()
