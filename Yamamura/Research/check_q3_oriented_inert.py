#!/usr/bin/env python3
"""Actual Q3 oriented-inert controls at p=503. Requires python-flint."""
from flint import fmpz_mod_poly_ctx, nmod_poly

P=503
X=nmod_poly([0,1],P)
S=nmod_poly([1,12,1],P)
H=nmod_poly([pow(i,-1,P) for i in range(1,484)],P)
def inv(a,f):
    g,b,_=a.xgcd(f)
    assert g==1
    return b%f

def quadratic_bit(a):
    v=pow(int(a)%P,(P-1)//2,P)
    assert v in (1,P-1)
    return int(v!=1)

def geom(n,f):
    a,w=1,X%f
    g,block=0,nmod_poly([1],P)
    while n:
        if n%2:
            g=(g+a*block)%f
            a=(a*w)%f
        block=((1+w)*block)%f
        w=w*w%f
        n//=2
    return g

def exact_probe():
    assert quadratic_bit(140) # discriminant of S
    assert pow(X,63,S)==1
    assert all(pow(X,63//q,S)!=1 for q in (3,7))
    hs=(1,2,4,8,16,31,32,47,55,59,61,62)
    etas=[]
    for g in (1,5):
        e=sum((pow(X,g*h%63,S) for h in hs),nmod_poly([],P))
        assert e.degree()==0
        etas.append(int(e[0]))
    assert etas==[329,302]
    b=lambda e:(435+411*e+80*e*e)%P
    bs=[b(e) for e in etas]
    assert quadratic_bit(bs[0]*bs[1])==1
    print("inert oriented probe",etas,bs,"negative",flush=True)

def check(a,b,e,r,expected_comp,expected_poly,expected_normal):
    n=9**a*49**b
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    assert n//P**(e-1)==483*P+r
    assert n%63==0
    assert pow(X,n,H).gcd(H)==1
    assert (pow(X,n,H)-1).gcd(H)==S and int(S(1))!=0
    # Complementary product: remainder the geometric series modulo the
    # nonsingular part of the short log, and use the derivative ratio on S.
    Hmon=H*pow(int(H.leading_coefficient()),-1,P)
    H0,rem=divmod(Hmon,S)
    assert rem==0 and H0.gcd(S)==1
    g0=(geom(n,H0)*inv(S,H0))%H0
    g1=(n%P)*inv((X*(X-1)*S.derivative())%S,S)
    comp=int(H0.resultant(g0))*int(S.resultant(g1))%P
    assert comp==expected_comp

    R=fmpz_mod_poly_ctx(P*P)
    F=R([1,12,1])
    z=pow(R([0,1]),P**2,F)
    assert pow(z,63,F)==1
    z=pow(z,pow(P,e-1,63),F)
    rr=[0]*63
    for k in range(1,483*P+r+1):
        if k%P==0:
            term=pow(k//P,-1,P*P)
        else:
            term=P*pow(k,-1,P*P)
        rr[k%63]+=term
    value=R(rr).compose_mod(z,F)
    cs=[int(k) for k in value.coeffs()]
    assert any(cs) and all(k%P==0 for k in cs)
    normalized=nmod_poly([k//P for k in cs],P)
    normal=int(S.resultant(normalized))%P
    assert normalized==nmod_poly(expected_poly,P)
    assert normal==expected_normal and quadratic_bit(comp*normal)==0
    print("actual inert local square",
          dict(a=a,b=b,e=e,r=r,comp=comp,normalized=normalized,normal=normal),flush=True)

if __name__=="__main__":
    exact_probe()
    check(140,68,91,364,286,[248,339],26)
    check(74,166,129,155,247,[224,128],152)
