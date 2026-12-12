#!/usr/bin/env python3
"""Verify Witt carry and first angular lifts in actual residue extensions."""
from flint import nmod_poly
from sympy import primerange


def eval_poly(P,x,F,p):
    z=nmod_poly([0],p)
    for c in reversed(list(P)):
        z=(z*x+c)%F
    return z


def reduce(P,p):
    return nmod_poly(list(map(int,P)),p)


def lift(x,F,p,k):
    m=p**k
    return reduce(x,m).pow_mod(p**((k-1)*F.degree()),reduce(F,m))


def divp(x,p,k,d):
    assert all(int(c)%p**d==0 for c in x)
    return nmod_poly([int(c)//p**d for c in x],p**(k-d))


def truncate_p(k,p,s,F):
    z=nmod_poly([0],p)
    t=nmod_poly([1],p)
    for j in range(1,k+1):
        t=t*s%F
        z+=pow(j,-1,p)*t
    return z


def dilog(x,F,p):
    z=nmod_poly([0],p)
    t=nmod_poly([1],p)
    for j in range(1,p):
        t=t*x%F
        z+=pow(j,-2,p)*t
    return z


def second_B(x,F,p):
    m=p**3
    P=reduce(F,m)
    t=lift(x,F,p,3)
    return divp(1-t.pow_mod(p,P)-(1-t).pow_mod(p,P),p,3,2)


def orbit_test(p,F):
    d=F.degree()
    X=nmod_poly([0,1],p)
    if d==1:
        x=nmod_poly([-int(F[0])],p)
    else:
        x=X%F
    inv=lambda a:a.pow_mod(p**d-2,F)
    y=(1-x)%F
    wx=lift(x,F,p,2)
    wy=lift(y,F,p,2)
    assert wx+wy==1
    a,b=second_B(x,F,p),dilog(x,F,p)
    A=x.pow_mod(p,F);B=y.pow_mod(p,F)
    invA,invB=inv(A),inv(B)
    zz=((x,a+A*b*invB),(y,a-b),
        (inv(x),-a*invA-b*invA*invB),
        (inv(y),-a*invB+b*invB*invB))
    for r,v in zz:
        assert (second_B(r,F,p)-dilog((1-r)%F,F,p)-v)%F==0
    if a or b:
        assert sum(v%F==0 for r,v in zz)<=1
    for r,_ in zz:
        s=r.pow_mod(p**(d-1),F)
        M=p*p;G=reduce(F,M)
        u=lift(s,F,p,2)
        for t in (0,1,p//2,p-1):
            k=(p-1)*p+t
            C=nmod_poly([0],M)
            w=nmod_poly([1],M)
            for j in range(1,k+1):
                w=w*u%G
                C+=(p*pow(j,-1,M) if j%p else pow(j//p,-1,M))*w
            rhs=(second_B(r,F,p)-dilog((1-r)%F,F,p)
                +r.pow_mod(p-1,F)*truncate_p(t,p,s,F))%F
            assert divp(C,p,2,1)==rhs
    return 16



def actual_square_class():
    from math import lcm,prod
    p,q,E=59,29,33878
    n=q**E
    N=1<<(n.bit_length()-1)
    assert 6*N<4*n<7*N
    pe=p**((n.bit_length()-1)//p.bit_length())
    while pe*p<=n:
        pe*=p
    assert n//pe==p-1 and n//(pe//p)%p==0
    roots=(4,5,12,15,16,21,45,48)
    angles=[]
    for x in roots:
        F=nmod_poly([-x,1],p)
        z=nmod_poly([x],p)
        angles.append(int((second_B(z,F,p)-dilog(1-z,F,p))[0]))
        assert pow(x,q,p)==1
    assert angles==[33,38,56,40,32,23,6,47]
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,p)],p)
    G=prod(X-r for r in roots)
    assert H.gcd(X.pow_mod(q,H)-1)==(X-1)*G
    c=int(H.leading_coefficient());B=H*pow(c,-1,p)
    M=p*(p**8-1);K=(X-1)*G*B
    assert X.pow_mod(M,K//X)==1
    Q,rem=divmod(X.pow_mod(n%M+M,K)-1,(X-1)*G)
    assert not rem
    R=int(B.resultant(Q))*pow(c,(n-1-G.degree())%(p-1),p)%p
    assert R==57 and R*prod(angles)%p==49
    p=11
    pe=1
    while pe*p<=n:
        pe*=p
    assert n//pe==8
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,9)],p)
    c=int(H.leading_coefficient());B=H*pow(c,-1,p)
    M=p*lcm(*(p**f.degree()-1 for f,e in H.factor()[1] if f!=X))
    assert X.pow_mod(M,((X-1)*B)//X)==1
    r=pow(q,E,M)+M
    assert H.gcd(X.pow_mod(r,H)-1)==1
    V,rem=divmod(X.pow_mod(r,(X-1)*B)-1,X-1)
    assert not rem
    u=int(B.resultant(V))*pow(c,(n-1)%(p-1),p)%p
    assert u==8 and pow(u,(p-1)//2,p)==p-1
    print("actual 29^33878 at p=59: eight depth-one roots in two two-pair classes, square unit 49 and equal signs; independent nonsquare at 11")


if __name__=="__main__":
    chosen=[(59,[55,1]),(59,[54,1]),(11,[1,1,1]),(61,[1,16,1]),(97,[1,18,1])]
    extra=set()
    for p0 in primerange(7,72):
        p=int(p0)
        P=nmod_poly([0]+[pow(j,-1,p) for j in range(1,p)],p)
        for F,k in P.factor()[1]:
            d=F.degree()
            if d in (3,5,8) and d not in extra:
                chosen.append((p,list(map(int,F))))
                extra.add(d)
    print("chosen fields",[(p,len(cs)-1) for p,cs in chosen])
    total=sum(orbit_test(p,nmod_poly(cs,p)) for p,cs in chosen)
    assert total>=80 and 8 in extra
    print(total,"independent Teichmüller/Witt angle comparisons")
    actual_square_class()
