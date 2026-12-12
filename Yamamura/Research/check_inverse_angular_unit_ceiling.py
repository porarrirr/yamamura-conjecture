#!/usr/bin/env python3
"""Exact inverse-site Hasse signs and an off-support real dual witness."""
from math import gcd, isqrt
from flint import nmod_poly

N = 5**142


def prime(p):
    return p > 1 and all(p%d for d in range(2,isqrt(p)+1))


def leading(n,p):
    P,e=1,0
    while P*p<=n:
        P*=p
        e+=1
    b=n//P
    t=n//(P//p)%p
    return e,b,t


def H(p,b):
    return nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)


def char(a,p):
    assert a%p
    return 1 if pow(a,(p-1)//2,p)==1 else -1


def S(b,z,h,m):
    v=nmod_poly([1],m)
    a=nmod_poly([0],m)
    for j in range(1,b+1):
        v=v*z%h
        a+=pow(j,-1,m)*v
    return a


def regular(p,Hb,J):
    X=nmod_poly([0,1],p)
    c=int(Hb.leading_coefficient())
    B=Hb*pow(c,-1,p)
    assert Hb.gcd(X.pow_mod(N,Hb)-1)==J
    den=(X-1)*J
    Q,rem=divmod(X.pow_mod(N,den*B)-1,den)
    assert not rem
    return int(B.resultant(Q))*pow(c,N-1-J.degree(),p)%p


def anchor19():
    p=19
    e,b,t=leading(N,p)
    assert (e,b,t)==(77,6,3)
    J=nmod_poly([1,15,1],p)
    assert J.factor()[1]==[(J,1)]
    m=p*p
    X=nmod_poly([0,1],m)
    h=nmod_poly([1,15,1],m)
    x=X.pow_mod(p*p,h)
    assert x.pow_mod(5,h)==1
    y=x.pow_mod(p,h)
    R=sum(x.pow_mod(k,h) for k in range(b))
    L=(S(b,x,h,m)+p*(R*S(p-1,y,h,m)+x.pow_mod(b,h)*S(t,y,h,m)))%h
    assert L==p*(17*X+3)
    a=int(J.resultant(nmod_poly([3,17],p)))
    r=regular(p,H(p,b),J)
    assert (a,r,a*r%p)==(8,2,16)
    assert char(a*r,p)==1
    # disc(J) is nonsquare and chi(-1)=-1: these cancel in epsilon_U.
    assert char(-int(J.discriminant())*a,p)==-1
    assert int(J(1))==17 and char(int(J(1)),p)==1
    negative=[t for t in range(p) if char(int(J(t)),p)<0]
    assert negative==[6,7,8,9,11,12,14,15,16,17]
    print("5^142, p=19: actual local square and Hasse pair (-,-), angular norm 8")


def norm_probe(t,p,e,b,angle_value,rational_unit,other_value,odd_packets):
    assert prime(p) and p%5==4 and t%19==4 and (t-2)%20==0
    assert t*t+t-1==5*19*p
    assert leading(N,p)[:2]==(e,b)
    X=nmod_poly([0,1],p)
    h=X*X-t*X+1
    h2=X*X+(t+1)*X+1
    assert h.factor()[1]==[(h,1)] and X.pow_mod(5,h)==1
    Hb=H(p,b)
    v=int(h.resultant(Hb%h))
    assert v==angle_value and char(v,p)==-1
    assert int(h2.resultant(Hb%h2))==other_value
    unit=regular(p,Hb,nmod_poly([1],p))
    assert unit==rational_unit
    c=int(Hb.leading_coefficient())
    B=Hb*pow(c,-1,p)
    w=X
    prev=int(B.resultant(w-1))
    total=1
    count=0
    for j in range(1,143):
        w=w.pow_mod(5,B)
        res=int(B.resultant(w-1))
        U=res*pow(prev,-1,p)*pow(c,4*pow(5,j-1,p-1),p)%p
        total=total*U%p
        count+=char(U,p)==-1
        prev=res
    assert count==odd_packets and total==unit
    print(f"real probe at t={t}: inverse dual prime {p}, no contacts, full unit {unit}, character {char(unit,p)}")


def composite_unit_controls():
    cases=0
    for p in (19,29,59,89):
        for d in (5,15):
            if p%d!=d-1: continue
            Q=p
            X=nmod_poly([0,1],p)
            f=X**d-1
            for J,e in f.factor()[1]:
                if J.degree()!=2 or X.pow_mod(d,J)!=1:continue
                if any(X.pow_mod(k,J)==1 for k in range(1,d) if d%k==0):continue
                v=(1-X)%J
                anti=(v*X.pow_mod((-pow(2,-1,d))%d,J))%J
                assert anti.pow_mod(Q,J)==-anti
                assert char(int(J.resultant(v)),p)==(-1)**((p+1)//2)
                for a in range(1,d):
                    if gcd(a,d)!=1:continue
                    u=(1-X.pow_mod(a,J))*v.pow_mod(p*p-2,J)%J
                    assert char(int(J.resultant(u)),p)==1
                    cases+=1
    assert cases>20
    print(f"{cases} exact inverse-field character controls")


def split_real_controls():
    d=15
    cases=0
    for p in (19,31,61):
        X=nmod_poly([0,1],p)
        for J,e in (X**d-1).factor()[1]:
            if any(X.pow_mod(k,J)==1 for k in (1,3,5)):continue
            f=J.degree()
            x=X%J
            y=x.pow_mod(p**f-2,J)
            assert y not in [x.pow_mod(p**j,J) for j in range(f)]
            delta=char((-1)**f,p)
            def bit(a):return char(int(J.resultant(a%J)),p)
            # Correct U_2 by the odd-order monomial; it becomes real.
            wx=(1+x)*x.pow_mod(-pow(2,-1,d)%d,J)%J
            wy=(1+y)*y.pow_mod(-pow(2,-1,d)%d,J)%J
            assert wx==wy and bit(1-x)*bit(1-y)==delta
            for a in range(2):
                for b in range(2):
                    assert bit(wx)**a*bit(wy)**b==bit(wx)**((a+b)%2)
                    if a==b==1:
                        assert bit(1-x)**a*bit(1-y)**b==delta
                    cases+=1
    assert cases==80
    print(f"{cases} exact mixed-involution and split conjugation folds")


if __name__=="__main__":
    S0=1<<(N.bit_length()-1)
    assert 6*S0<4*N<7*S0
    anchor19()
    norm_probe(4602,222979,18,966,35074,198830,29877,65)
    norm_probe(10302,1117279,16,304,851958,961755,212996,70)
    composite_unit_controls()
    split_real_controls()
