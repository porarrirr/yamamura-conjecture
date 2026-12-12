#!/usr/bin/env python3
"""Tame local square and Hasse tests without a machine-word modulus limit."""
from argparse import ArgumentParser
from flint import fmpz, fmpz_mod_poly_ctx

def e_band(n,p):
    a,e=1,0
    while a*p<=n:a*=p;e+=1
    return a,e

def normalized(n,p,e,pk,ctx):
    data=[0]*(n+1)
    data[0]=pow(p,e,pk)
    if p>n:
        data[1]=1
        for k in range(2,n+1):
            data[k]=-(pk//k)*data[pk%k]%pk
    else:
        for k in range(1,n+1):
            j,d=0,k
            while d%p==0:d//=p;j+=1
            if e-j>=1 and pow(p,e-j,pk)==0:continue
            data[k]=pow(p,e-j,pk)*pow(d,-1,pk)%pk
    return ctx(data)

def chi(a,p):
    z=pow(int(a)%p,(p-1)//2,p)
    assert z in (1,p-1)
    return 1 if z==1 else -1

def info(n,p,limit,data=None):
    assert n>1 and p>2 and n%p and fmpz(p).is_prime()
    _,e=e_band(n,p)
    C=fmpz_mod_poly_ctx(p); X=C.gen(); G=(X**n-1)//(X-1)
    H=normalized(n,p,e,p,C) if data is None else C(data)
    D=G.gcd(H)
    if D.degree()<2:
        return {'geometric_contacts':D.degree()}
    reg=int((G//D).resultant(H))
    assert reg
    todo=[g for g,k in D.factor()[1] if k==1]
    assert sum(g.degree() for g in todo)==D.degree()
    out=[]
    for k in range(2,limit+1):
        if not todo:break
        pk=p**k; K=fmpz_mod_poly_ctx(pk); F=normalized(n,p,e,pk,K) if data is None else K(data); Y=K.gen()
        deferred=[]
        for g in todo:
            coeffs=list(map(int,g))
            q=K(coeffs); d=g.degree()
            z=Y.pow_mod(p**(d*(k-1)),q)
            assert z.pow_mod(p**d,q)==z
            assert z.pow_mod(n,q)==K(1)
            v=list(map(int,(F%q if z==Y else F.compose_mod(z,q))))
            if not any(v):
                deferred.append(g)
                continue
            div=1; depth=0
            while all(c%(div*p)==0 for c in v):
                div*=p; depth+=1
            assert 1<=depth<k
            u=C([c//div for c in v]); angular=int(g.resultant(u))
            assert angular
            out.append((g,depth,angular))
        todo=deferred
    if todo:
        return {'geometric_contacts':D.degree(),'status':'unresolved','precision':limit,
                'unresolved_degrees':[g.degree() for g in todo]}
    U=reg; V=1; odd=C(1); val=0
    for g,depth,v in out:
        val+=depth*g.degree()
        U=U*v%p
        if depth%2:odd*=g;V=V*v%p
    r=odd.degree()
    if r:
        s=(-1)**(r*(r-1)//2)
        disc=s*int(odd.resultant(odd.derivative()))
        eps=chi(s*pow(U,r,p)*V*disc,p)
    else:
        eps=1
    return {'geometric_contacts':D.degree(),'valuation':val,'unit':U,
            'local_square':val%2==0 and chi(U,p)==1,
            'signs':(eps,eps*chi(odd(1),p)),
            'factors':[(str(g),j,v) for g,j,v in out]}

def wide_synthetic():
    # Fixed small geometry, wide prime and unequal depths. This polynomial
    # is deliberately manufactured and is NOT an actual harmonic input.
    n=25
    p=(2**64//n+1)*n+1
    while not fmpz(p).is_prime():p+=n
    g=2
    while pow(g,(p-1)//5,p)==1:g+=1
    t=pow(g,(p-1)//n,p)
    assert pow(t,n,p)==1 and pow(t,n//5,p)!=1
    r,s=t,t*t%p
    mod=p**5
    R=pow(r,p**4,mod); S=pow(s,p**4,mod)
    assert pow(R,n,mod)==pow(S,n,mod)==1
    a,b=R+p,S+2*p**3
    data=[a*b,-a-b,1]
    q=info(n,p,5,data)
    assert q['valuation']==4 and sorted(j for _,j,_ in q['factors'])==[1,3]
    v=(-2*(r-s)**2)%p
    w=1
    for i in range(25):
        t0=pow(t,i,p)
        if t0 not in (1,r,s):w=w*((t0-r)*(t0-s)%p)%p
    U=v*w%p
    eps=chi(2,p)
    assert q['unit']==U and q['local_square']==(chi(U,p)==1)
    assert q['signs']==(eps,eps*chi((1-r)*(1-s),p))
    print("Manufactured wide-prime (1,3)-depth contact control",p,q)

if __name__=='__main__':
    ap=ArgumentParser(__doc__)
    ap.add_argument('--degree',type=int)
    ap.add_argument('--prime',type=int)
    ap.add_argument('--precision',type=int,default=6)
    args=ap.parse_args()
    if args.degree is not None:
        print(info(args.degree,args.prime,args.precision))
    else:
        for n,p,v,u,expected in ((53361,43,2,36,(-1,1)),(56169,1423,2,1141,(-1,1))):
            q=info(n,p,6)
            assert (q['valuation'],q['unit'],q['local_square'],q['signs'])==(v,u,True,expected),q
            print(n,p,q)
        wide_synthetic()
        assert info(53361,2**89-1,4)=={'geometric_contacts':0}
        print('Both exact angular profiles and an 89-bit prime noncollision control passed.')
