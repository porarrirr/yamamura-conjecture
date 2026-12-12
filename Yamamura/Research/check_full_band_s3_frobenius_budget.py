#!/usr/bin/env python3
"""Exact finite-log symmetries and an actual full-band angular witness."""
from math import prod
from flint import nmod_poly


def fl(p):
    return nmod_poly([0]+[pow(j,-1,p) for j in range(1,p)],p)


def images(a,p):
    return {a,(1-a)%p,pow(a,-1,p),pow(1-a,-1,p),
            a*pow(a-1,-1,p)%p,(a-1)*pow(a,-1,p)%p}


def rational_control():
    count=0
    for p in (7,11,13,17,23,59,1093):
        X=nmod_poly([0,1],p)
        L=fl(p)
        assert L(0)==0 and L(1)==0
        for a in range(2,p):
            b=int(L(a))
            assert int(L(1-a))==b
            assert (b+a*int(L(pow(a,-1,p))))%p==0
            if not b:
                z=X-a
                assert L%z**2==0 and L%z**3!=0
                assert all(L(y)==0 for y in images(a,p))
            count+=1
        assert (L(-1)==0)==(pow(2,p-1,p*p)==1)
    assert fl(1093)(-1)==0
    print(count,"exact rational finite-log transformation controls and exceptional Wieferich case")


def actual_full():
    p,q,E=59,29,488
    n=q**E
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    pe=p
    while pe*p<=n:
        pe*=p
    assert n//pe==p-1 and n//(pe//p)%p==33
    X=nmod_poly([0,1],p)
    H=fl(p)
    G=H.gcd(X.pow_mod(n,H)-1)
    assert G(1)==0
    G=G//(X-1)
    roots=(4,5,12,15,16,21,45,48)
    assert G==prod(X-r for r in roots)
    assert all(pow(r,q,p)==1 for r in roots)
    assert images(4,p)=={4,15,21,39,45,56}
    assert images(5,p)=={5,12,16,44,48,55}
    assert all(H(r)==0 for r in images(4,p)|images(5,p))
    c=int(H.leading_coefficient())
    B=H*pow(c,-1,p)
    Q,rem=divmod(X.pow_mod(n,(X-1)*G*B)-1,(X-1)*G)
    assert not rem
    R=int(B.resultant(Q))*pow(c,n-1-G.degree(),p)%p
    assert R==17
    us=[]
    for x in roots:
        m=p*p;step=pe//p
        z=pow(pow(x,p,m),step,m)
        u=1;s=0
        for j in range(1,n//step+1):
            u=u*z%m
            if j%p:s+=p*pow(j,-1,m)*u
            else:s+=pow(j//p,-1,m)*u
        s=(s+pe)%m
        assert s and s%p==0
        us.append(s//p)
    assert us==[1,39,2,4,19,11,40,13]
    a=R*prod(us)%p
    assert a==47 and pow(a,(p-1)//2,p)==p-1
    print("actual n=29^488, p=59: two S3 groups, eight active roots, angular unit 47 nonsquare")



def nonrational_orbit(p,q,coeff):
    X=nmod_poly([0,1],p)
    H=fl(p);F=nmod_poly(coeff,p)
    assert F.factor()[1]==[(F,1)] and not H%F
    assert X.pow_mod(q*q,F)==1 and X.pow_mod(p,F)*X%F==1
    x=X%F
    inv=lambda a:a.pow_mod(p**F.degree()-2,F)
    ys=(x,inv(x),(1-x)%F,inv(1-x),(x*inv(x-1))%F,((x-1)*inv(x))%F)
    assert len(set(tuple(map(int,y)) for y in ys))==6
    def heval(y):
        v=nmod_poly([0],p)
        for c in reversed(list(H)):
            v=(v*y+c)%F
        return v
    assert all(heval(y)==0 for y in ys)
    assert sum(y.pow_mod(q*q,F)==1 for y in ys)==2
    print(f"p={p}, q={q}, exact even S3 orbit: six roots, only one odd inverse pair")


def odd_degree_control():
    p,q=11,7
    X=nmod_poly([0,1],p)
    F=nmod_poly([1]*q,p).factor()[1][0][0]
    assert F.degree()==3
    x=X%F
    inv=lambda a:a.pow_mod(p**3-2,F)
    ys=(x,inv(x),(1-x)%F,inv(1-x),(x*inv(x-1))%F,((x-1)*inv(x))%F)
    orbit={tuple(map(int,y.pow_mod(p**i,F))) for y in ys for i in range(3)}
    assert len(orbit)==18 and fl(p)%F!=0
    print("odd-degree control p=11, q=7: eighteen images cannot fit the full band")


def cube_full():
    p,n=11,3**478
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    pe=p
    while pe*p<=n:
        pe*=p
    b=n//pe
    assert b==p-1
    X=nmod_poly([0,1],p);H=fl(p)
    G=H.gcd(X.pow_mod(n,H)-1)//(X-1)
    assert G==X**2+X+1
    c=int(H.leading_coefficient())
    B=H*pow(c,-1,p)
    Q,rem=divmod(X.pow_mod(n,(X-1)*G*B)-1,(X-1)*G)
    assert not rem
    R=int(B.resultant(Q))*pow(c,n-1-G.degree(),p)%p
    assert R==1
    m=p*p
    F=nmod_poly(list(map(int,G)),m)
    xx=nmod_poly([0,1],m)
    t=pe//p;z=xx.pow_mod(p*p,F).pow_mod(t,F)
    u=nmod_poly([1],m);s=nmod_poly([0],m)
    for i in range(1,n//t+1):
        u=u*z%F
        s+=(p*pow(i,-1,m) if i%p else pow(i//p,-1,m))*u
    s+=pe
    assert s==nmod_poly([66,110],m)
    U=int(G.resultant(nmod_poly([6,10],p)))
    assert U==10 and pow(U,(p-1)//2,p)==p-1
    print("actual n=3^478,p=11: unique quadratic contact, depth one, angular norm 10 nonsquare")


if __name__=="__main__":
    rational_control()
    nonrational_orbit(11,3,[1,1,1])
    nonrational_orbit(61,31,[1,16,1])
    nonrational_orbit(97,7,[1,18,1])
    odd_degree_control()
    actual_full()
    cube_full()
