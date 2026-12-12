#!/usr/bin/env python3
"""Exact scalar formulas and actual Band-4 two-sign anchor."""
from math import isqrt,lcm
from flint import nmod_poly
from sympy import primitive_root,n_order

def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))

def chi(a,p):
    t=pow(int(a)%p,(p-1)//2,p)
    assert t in (1,p-1)
    return -1 if t==p-1 else 1

def poly_product(X,V):
    a=X**0
    for v in V:a*=v
    return a

def scalar_formula(n,p,g,b,gamma):
    # b plays the role of the leading constant's inverse.
    if gamma==1:
        w= n*pow(int(g(1)),-1,p)%p
    elif not g(gamma):
        w= n*pow(gamma*(gamma-1)*int(g.derivative()(gamma)),-1,p)%p
    else:
        assert pow(gamma,n,p)==(-pow(b,n,p))%p
        w=(pow(b,n,p)+1)*pow((1-gamma)*int(g(gamma)),-1,p)%p
    return w

def synthetic_controls():
    count=0;n=25
    for p in [101,151,251,149,199,349]:
        assert prime(p)
        X=nmod_poly([0,1],p);G=nmod_poly([1]*n,p)
        F=[a for a,e in G.factor()[1] if e==1]
        for k in (1,2,3,4):
            if k>=len(F):continue
            g=poly_product(X,F[:k])
            if g.degree()%2:continue
            w=G//g
            for gamma in [1,2,3,5,7,11,13,17,19]:
                # Choose b so the nonconstant factor has constant 1.
                b=(-gamma*int(g[0]))%p
                P=(g*(X-gamma))*pow(b,-1,p)
                if G.gcd(P)!=g:continue
                W=scalar_formula(n,p,g,b,gamma)
                r=int(w.resultant(X*(P//g)))
                assert chi(r,p)==chi(W,p)
                if gamma!=1 and g(gamma):
                    first=(pow(b,n,p)+1)*int(P(1))*int(P.derivative()(gamma))
                    second=(pow(b,n,p)+1)*b*(1-gamma)*int(P.derivative()(gamma))
                    assert chi(first,p)==chi(W*int(g(1)),p)
                    assert chi(second,p)==chi(W,p)
                count+=1
    print("synthetic resultant and scalar sign controls",count)
    assert count>=100

def band(n,p):
    a=1;pa=p
    while pa*p<=n:pa*=p;a+=1
    return a,pa,n//pa

def complete_actual(s,p,expect):
    n=s*s;a,pa,b=band(n,p)
    assert prime(p) and n%p and b==4
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,5)],p)
    P=H//X
    g=P.gcd(X.pow_mod(n,P)-1)
    assert g.degree()==2
    gamma=-int((P//g)[0])*pow(int((P//g)[1]),-1,p)%p
    assert gamma not in (0,1) and g(gamma)
    rr=[x for x in range(1,p) if g(x)==0]
    assert len(rr)==2
    digits=[]
    for x in rr:
        z=pow(x,p,p*p)
        assert pow(z,n,p*p)==1
        K=n//(pa//p)
        residue=(int(a==1)*p+sum(pow(z,j*pa,p*p)*pow(j,-1,p*p) for j in range(1,5))
                 +p*sum(pow(z,j*(pa//p),p*p)*pow(j,-1,p*p) for j in range(1,K+1) if j%p))%(p*p)
        assert residue and residue%p==0
        digits.append(residue//p)
    den=(X-1)*g
    w,rem=divmod(X.pow_mod(n,den*H)-1,den)
    assert not rem
    regular=int(H.resultant(w))*pow(int(H.leading_coefficient()),n-3-w.degree(),p)%p
    unit=regular*digits[0]*digits[1]%p
    assert chi(unit,p)==1
    r=scalar_formula(n,p,g,4,gamma)
    num=pow(4,n,p)+1
    a1=chi(num*int(P(1))*int(P.derivative()(gamma)),p)
    b1=chi(num*4*(1-gamma)*int(P.derivative()(gamma)),p)
    assert (a1,b1)==(chi(int(g(1))*r,p),chi(r,p))==expect
    closure=(regular,unit,list(digits))
    print("actual",s,p,"stationary",rr,"leftover",gamma,"signs",expect,"regular/unit/digits",closure)
    return closure

if __name__=="__main__":
    synthetic_controls()
    assert complete_actual(1315485,811,(-1,1))==(741,308,[623,654])
    assert complete_actual(1319661915,331,(1,-1))==(97,16,[66,6])
    n=1315485**2
    assert band(n,7)==(14,7**14,2) and n%7
    unit=(pow(2,n,7)+1)*pow(3,-1,7)%7
    assert unit==3 and chi(unit,7)==-1
    period=lcm(811*810,7*6)
    assert pow(11*11,int(n_order(11*11,period)),period)==1
    assert n%811 and n//811**3==3244
    print("independent outside witness 7, nonsquare unit 3")
