#!/usr/bin/env python3
"""Two exact Q3 partial-inert squareclasses; no large degree-n polynomial."""
from flint import nmod_poly, fmpz_mod_poly_ctx
from math import gcd
from sympy import Poly, Rational, isprime, resultant, symbols

p=36847
p2=p*p
m=15914
X=nmod_poly([0,1],p)
H=nmod_poly([pow(j,-1,p) for j in range(1,m+1)],p)
cap=3**10*7**6
S=nmod_poly([22966,11812,1],p)
hs=(1,2,4,8,16,31,32,47,55,59,61,62)

def inv(a,f):
    g,b,_=a.xgcd(f)
    assert g==1
    return b%f

def leg(a):
    return pow(int(a)%p,(p-1)//2,p)

def complementary(n):
    monic=H*pow(int(H.leading_coefficient()),-1,p)
    H0,rem=divmod(monic,S)
    assert rem==0 and H0.gcd(S)==1
    # Divide after reduction modulo H0*(X-1), thus including the identity
    # exclusion even if H0 had a root at 1.
    V=pow(X,n,H0*(X-1))-1
    D,rem=divmod(V,X-1);assert rem==0
    Q0=D*inv(S,H0)%H0
    Q1=(n%p)*inv((X*(X-1)*S.derivative())%S,S)
    return int(H0.resultant(Q0))*int(S.resultant(Q1))%p

def sparse(z,S2,d,e,r):
    # Leading two denominator layers, grouped by coefficients modulo d.
    C=z.context();w=pow(z,pow(p,e-1,d),S2);wp=pow(w,p,S2)
    short=[0]*d;short_r=[0]*d
    for j in range(1,p):
        c=pow(j,-1,p);short[j%d]+=c
        if j<=r:short_r[j%d]+=c
    shortv=C(short).compose_mod(w,S2)
    shortr=C(short_r).compose_mod(w,S2)
    geom=C([]); no_p=[0]*d
    for j in range(1,m+1):
        geom+=pow(wp,(j-1)%d,S2)
        no_p[j%d]+=pow(j,-1,p2)
    return (C(no_p).compose_mod(wp,S2)
            +p*((geom*shortv+pow(wp,m%d,S2)*shortr)%S2))%S2

def check_seed(a,b,e,r,cv,unit_coeff,uv,full):
    n=3**(2*a)*7**(2*b);h=(n+1)//2
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M and n//p**(e-1)==m*p+r
    assert n%cap==0
    c=complementary(n)
    assert c==cv
    C=fmpz_mod_poly_ctx(p2);S2=C([22966,11812,1])
    z=pow(C([0,1]),p*p,S2)
    assert pow(z,441,S2)==1
    u=pow(z,49*pow(49,-1,9),S2)
    v=pow(z,9*pow(9,-1,49),S2);vi=pow(v,48,S2)
    assert u.degree()==0 and z==u*v%S2
    y=(v+vi)%S2;s=(v-vi)%S2
    assert y.degree()==0 and pow(z,p,S2)==u*vi%S2
    assert pow(u,p,S2)==u and pow(v,p,S2)==vi
    A=sparse(z,S2,441,e,r)
    B=sparse(u*vi%S2,S2,441,e,r)
    ac=[int(x) for x in A.coeffs()];bc=[int(x) for x in B.coeffs()]
    assert any(ac) and all(x%p==0 for x in ac)
    assert any(bc) and all(x%p==0 for x in bc)
    assert [x//p for x in ac]==unit_coeff
    uu=int(S.resultant(nmod_poly(unit_coeff,p)))%p
    assert uu==uv and c*uu%p==full
    print("actual 7-only inert class",a,b,"e,r",e,r,
          "complement/stationary/product",c,uu,full,"sign",leg(full),flush=True)

    # Direct scalar jet recovery at the genuine known depth-one pair.
    aa=pow(v,(-h)%49,S2)*A%S2
    bb=pow(v,h%49,S2)*B%S2
    p0=(aa+bb)%S2
    d0=((bb-aa)*inv(s,S2))%S2
    assert p0.degree()==d0.degree()==0
    Y=int(y[0]);U=int(u[0]);p0=int(p0[0]);d0=int(d0[0]);hh=h%p2
    W=(U*U+1-U*Y)%p2
    Delta=(2*(U*U-1)-4*hh*W)%p2
    d1=((hh*p0-Y*d0)*pow(Y*Y-4,-1,p2))%p2
    R0=((U+1)*p0-(U-1)*(Y+2)*d0)%p2
    ci=pow((U+1)*(Y-2),-1,p2)
    R1=ci*(-hh*(U-1)*R0+Delta*d0)%p2
    R2=ci*(-(U+1+hh*(U-1))*R1+4*hh*U*d0+Delta*d1)%p2
    assert all(k%p==0 for k in (p0,d0,R0,R1,R2)) and any((R0,R1,R2))
    if a==130:
        assert [k//p for k in (p0,d0,R0,R1,R2)]==[13963,18067,28005,15824,31181]
    print("two paired and three scalar depth-one digits",
          [k//p for k in (p0,d0,R0,R1,R2)],flush=True)

def escape_probe():
    # The sole extra odd support is band-one at the square local seed.
    x=symbols("x")
    f=x**3-21*x-28
    c=lambda a:(a+18)**2+63
    q=843823
    n=3**260*7**204
    assert isprime(q) and q**50 < n < 2*q**50 and n%q
    assert resultant(f,c(x),x)==64*q
    at2=[c(t)%64 for t in (9,20,35)]
    assert at2==[24,35,56]
    vv=[(u&-u).bit_length()-1 for u in at2]
    ww=[u>>v for u,v in zip(at2,vv)]
    dyadic=[]
    for k in range(3):
        dyadic.append(sum(((a*a-1)//8)*vv[(j+k)%3]
                      +((a-1)//2)*((ww[(j+k)%3]-1)//2)
                      for j,a in enumerate((7,5,7)))%2)
    assert dyadic==[0,1,1]
    atp=[c(t)%p for t in (22410,31817,19467)]
    assert atp==[16850,27400,30647]
    assert [leg(t) for t in atp]==[p-1,p-1,1]
    print("escape probe",q,"leading band",n//q**50,"dyadic rotation bits",dyadic,
          "neutralized p",p,flush=True)


if __name__=="__main__":
    assert isprime(p) and p%63==55
    assert (p-1)%9==0 and (p-1)%27!=0 and (p+1)%49==0 and (p+1)%343!=0
    assert (pow(X,cap,H)-1).gcd(H)==S
    assert S.factor()[1]==[(S,1)]
    assert pow(X,441,S)==1 and all(pow(X,441//q,S)!=1 for q in (3,7))
    z=pow(X,7,S)
    eta=[sum((pow(z,j*h%63,S) for h in hs),nmod_poly([],p)) for j in (1,5,25)]
    assert all(x.degree()==0 for x in eta)
    vals=[int(x[0]) for x in eta]
    b=[(435+411*x+80*x*x)%p for x in vals]
    assert vals==[22410,31817,19467] and b==[4887,25980,10645]
    assert [leg(k) for k in b]==[1,p-1,p-1]
    assert leg(b[0]*b[1])==p-1
    x,t=symbols("x t")
    cb=Poly(resultant(x**3-21*x-28,t-(435+411*x+80*x*x),x),t)
    assert cb.all_coeffs()==[1,-4665,4014,-8]
    assert (2*4665)**2-16*4014==86984676
    f0=x**3-21*x-28
    assert resultant(f0,3+2*x,x)==-1
    assert resultant(f0,1+x,x)==8
    assert all(q not in hs for q in (5,11,13))
    assert all(q in hs for q in (1,2,4,8))
    assert all((int(f0.subs(x,a))*int(f0.subs(x,c)) < 0)
               for a,c in ((-4,-3),(5,6)))
    assert f0.subs(x,-Rational(3,2))>0 and f0.subs(x,-1)<0
    Q=nmod_poly([86984676,-64,-18660,0,1],p)
    fac=Q.factor()[1]
    assert [(f.degree(),k) for f,k in fac]==[(2,1),(2,1)]
    check_seed(130,102,64,14093,12561,[9204,1349],6977,15931)
    check_seed(869,36,194,8324,22070,[7070,4733],8181,4370)
    assert leg(15931)==1 and leg(4370)==p-1
    escape_probe()
