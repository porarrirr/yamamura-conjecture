#!/usr/bin/env python3
"""An actual square four-dimensional contact invisible to quadratic mod-four marks."""
from math import isqrt,lcm,gcd,prod
from flint import fmpz_mat,fmpz_mod_poly_ctx,nmod_poly

p=77479
aux=97
s=497212957315112297452838283166497637527357971227953563686518174097292015078900283753825015479765676961191416704896800967430853669993991941189723609837130319640700260616473958761405115977346437835969152820911828930090077326365265
n=s*s
qs=(3,5,13,37,149,349,3001497721)
order=1126123570770837015
period=270826880945795426088414240

def ch(x,l):
    z=pow(int(x)%l,(l-1)//2,l)
    assert z in (1,l-1)
    return 1 if z==1 else -1

def prime_trial(x):
    return x%2 and all(x%d for d in range(3,isqrt(x)+1,2))

def power_sum(e,X,Q):
    if e==0:return X**0,X-X
    a,b=power_sum(e//2,X,Q)
    t=a*a%Q;u=b*(1+a)%Q
    return (t*X%Q,(u+t)%Q) if e%2 else (t,u)

if __name__ == "__main__":
    assert s%2 and gcd(n,p*aux)==1
    L=1<<(n.bit_length()-1)
    assert n.bit_length()==1513 and 6*L<4*n<7*L
    assert all(prime_trial(x) for x in (p,aux,*qs))
    assert prod(qs)==order and n%order==0 and lcm(p,p-1,order,aux,aux-1)==period
    assert n//p**93==5 and n//p**92==387397
    assert n//aux**229==2
    X=nmod_poly([0,1],p)
    B=nmod_poly([0]+[pow(j,-1,p) for j in range(1,6)],p)
    g=5*(B//X)
    assert [u.degree() for u,e in g.factor()[1]]==[4]
    assert X.pow_mod(order,g)==1 and all(X.pow_mod(order//q,g)!=1 for q in qs)
    assert all(ch(p,q)==1 for q in qs)
    e=n-1
    short=1+(n-1)%period
    _,GmodB=power_sum(short,X,B)
    assert B.gcd(GmodB)==g

    D=(X-1)*g
    assert X.pow_mod(period,(B//X)*D)==1
    W,r=divmod(X.pow_mod(short,B*D)-1,D)
    assert not r
    _,Gmod=power_sum(short,X,B*g)
    W2,r2=divmod(Gmod,g)
    assert not r2 and W2==W
    reg=pow(int(B.leading_coefficient()),(e-4-W.degree())%(p-1),p)*int(B.resultant(W))%p
    assert reg==77338 and ch(reg,p)==1

    M=fmpz_mod_poly_ctx(p*p);Z=M([0,1])
    # The rational-coefficient quartic lift used for independent digits:
    F=M([60,30,20,15,12])*pow(12,-1,p*p)
    Y=Z.pow_mod(p**4,F)
    assert [int(c) for c in Y.coeffs()]==[1652239675,3420542893,419316348,5794964326]
    assert Y.pow_mod(order,F)==1 and Y.pow_mod(p**92%order,F)==Y
    m=n//p**92
    cs=[pow(j//p,-1,p*p) if j%p==0 else p*pow(j,-1,p*p) for j in range(1,m+1)]
    asc=M([0]);w=M([1])
    for c in cs:
        w=w*Y%F
        asc=(asc+c*w)%F
    desc=M([0])
    for c in reversed(cs):
        desc=(desc*Y+c)%F
    desc=desc*Y%F
    digits=[44456,29471,4049,67246]
    assert asc==desc==M([p*c for c in digits])
    U=nmod_poly(digits,p)
    angular=int(g.resultant(U))
    assert angular==33230
    assert reg*angular%p==40789 and ch(40789,p)==1

    def trace(A):
        a=sum((A.pow_mod(p**i,g) for i in range(4)),nmod_poly([],p))%g
        assert a.degree()<=0
        return int(a[0])
    signs=[]
    for A in (U,U*(1-X)%g):
        gram=[[trace(A*X**(i+j)%g) for j in range(4)] for i in range(4)]
        sign=ch(-1,p)**6*ch(fmpz_mat(gram).det(),p)
        signs.append(sign)
    assert signs==[-1,1] and ch(g(1),p)==-1
    outside=(pow(2,n%96,aux)+1)*pow(3,-1,aux)%aux
    assert outside==56 and ch(outside,aux)==-1
    print("degree bits",n.bit_length(),"order",order,"all quadratic fields split")
    print("exact depth-one quartic",digits,"regular/full",reg,reg*angular%p,"Hasse",signs)
    print("separate Band-2 nonresidue at",aux,":",outside)
