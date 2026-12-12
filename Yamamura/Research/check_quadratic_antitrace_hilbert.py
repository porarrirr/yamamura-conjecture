#!/usr/bin/env python3
"""Exact finite calculations for the quadratic anti-trace probe."""
from argparse import ArgumentParser
from math import isqrt

from flint import nmod_poly as F


def power(n, p):
    e, P = 0, 1
    while P*p <= n:
        e, P = e+1, P*p
    return e, P


def chi(a, p):
    a %= p
    assert a
    c = pow(a, (p-1)//2, p)
    assert c in (1, p-1)
    return 1 if c == 1 else -1


def strict_q3(n):
    M = 1 << (n.bit_length()-1)
    return 6*M < 4*n < 7*M


def primes_to(n):
    flags = bytearray(b'\1')*(n+1)
    flags[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = b'\0'*((n-p*p)//p+1)
    return (i for i, b in enumerate(flags) if b)


def hdata(n, p):
    e, P = power(n, p)
    X = F([0,1], p)
    H = F([int(e == 0)] + [pow(k,-1,p) for k in range(1,n//P+1)], p)
    G = H.gcd(X.pow_mod(n,H)-1)
    if not G(1):
        G = G//(X-1)
    return X,H,G,e,P


def lifted_unit(n, p, g, e, P):
    """Depth-one digit in the unramified field of a contact factor."""
    assert e >= 2
    f = g.degree()
    mod = p*p
    gg = F([int(x) for x in g],mod)
    XX = F([0,1],mod)
    z = XX.pow_mod(p**f,gg)
    assert (z.pow_mod(n,gg)-1).is_zero()
    res = F([],mod)
    for j in range(1,n//(P//p)+1):
        c = pow(j//p,-1,mod) if j%p == 0 else p*pow(j,-1,mod)
        res = (res+c*z.pow_mod(j*(P//p),gg))%gg
    assert all(int(x)%p == 0 for x in res)
    digit = F([int(x)//p for x in res],p)
    result = int(g.resultant(digit))
    assert result, ("not depth one",p,g)
    return result, digit


def regular_resultant(X,H,cut,a,c):
    """Res((X^a-c)/cut,H) by a short polynomial division."""
    Q,R = divmod(X.pow_mod(a,H*cut)-c,cut)
    assert R.is_zero() and Q.gcd(H).degree() == 0
    extra = a-cut.degree()-Q.degree()
    assert extra >= 0
    p = int(H.modulus())
    return (int(Q.resultant(H))*pow(int(H.leading_coefficient()),extra,p)
            *pow(-1,H.degree()*extra,p))%p


def root_of_prime_order(q,p):
    return next(z for a in range(2,p) if (z:=pow(a,(p-1)//q,p)) != 1)


def product_poly(xs):
    xs = list(xs)
    while len(xs) > 1:
        ys = [xs[i]*xs[i+1] for i in range(0,len(xs)-1,2)]
        if len(xs)%2:
            ys.append(xs[-1])
        xs = ys
    return xs[0]


def odd_rational_depth(q,p,r):
    n=q*q
    e,P=power(n,p)
    mod=p*p
    z=pow(r,p,mod)
    assert pow(z,n,mod)==1
    value=P
    for j in range(1,n+1):
        d,Pj=0,1
        while j%(p*Pj)==0:
            d,Pj=d+1,p*Pj
        value+=p**(e-d)*pow(j//Pj,-1,mod)*pow(z,j,mod)
    residue=value%mod
    assert residue and residue%p==0
    return residue//p


def singleton_probes(q,p,X,H,G):
    assert p%q==1 and G.degree()==1
    r=(-int(G[0]))%p
    dig=odd_rational_depth(q,p,r)
    z=root_of_prime_order(q,p)
    labels=[[],[]]
    for a in range(1,q):
        labels[int(chi(a,q)==-1)].append(pow(z,a,p))
    polys=[product_poly(X-y for y in packet) for packet in labels]
    L=[int(g.resultant(H)) for g in polys]
    U=[int(g(X**q).resultant(H)) for g in polys]
    assert (L+U).count(0)==1
    if q%4==3:
        t=1
        for y in labels[0]:
            t=t*(1-y)%p
    else:
        t=sum(chi(a,q)*pow(z,a,p) for a in range(1,q))%p
    assert t*t%p==(q if q%4==1 else -q)%p
    probes=[(L[1]*U[1 ^ swap]-L[0]*U[swap])*t%p for swap in range(2)]
    pair=[chi(x,p) for x in probes]
    opposition=chi(U[0]*U[1],p) if 0 in L else chi(-L[0]*L[1],p)
    assert pair[0]*pair[1]==opposition
    return r,dig,probes,pair


def prime_square_census(bound):
    q=79
    assert strict_q3(q*q)
    tried=0
    found={}
    for p in primes_to(bound):
        if p%q!=1:
            continue
        tried+=1
        X,H,G,_,_=hdata(q*q,p)
        if G.degree():
            found[p]=singleton_probes(q,p,X,H,G)
    expected={317:(218,[192,196],[-1,1]),137303:(66228,[102122,49402],[1,1])}
    assert set(found)==set(p for p in expected if p<=bound)
    for p,(r,_,probes,signs) in found.items():
        assert (r,probes,signs)==expected[p]
    if bound==1_000_000:
        assert tried==1029
    print("prime square census",bound,tried,found,flush=True)


def split_tower(n,p,a,X,H,G,e,P):
    z=root_of_prime_order(3,p)
    labels=[z,z*z%p]
    depths=[0,0]
    units=[1,1]
    places={}
    for g,mul in G.factor()[1]:
        assert mul==1
        j=0
        x=X%g
        while not (x-1).is_zero():
            j+=1
            x=x.pow_mod(3,g)
            assert j<=a
        assert j>=1
        y=X.pow_mod(3**(j-1),g)
        assert y.degree()==0
        side=labels.index(int(y[0]))
        key=j,side
        ang,_=lifted_unit(n,p,g,e,P)
        depths[side]+=g.degree()
        units[side]=units[side]*ang%p
        places[key]=places.get(key,F([1],p))*g
    for j in range(1,a+1):
        for side in range(2):
            cut=places.get((j,side),F([1],p))
            units[side]=units[side]*regular_resultant(X,H,cut,3**(j-1),labels[side])%p
    assert all(units)
    a0,a1=depths
    b0,b1=units
    total=a0+a1
    u=b0*b1%p
    t=(z-z*z)%p
    if a0<a1:
        eR,uR=a0,-t*b0
    elif a1<a0:
        eR,uR=a1,t*b1
    elif b0!=b1:
        eR,uR=a0,-t*(b0-b1)
    else:
        return 1,(depths,units)  # D is square here.
    s=chi((-1)**(total*eR)*pow(u,eR,p)*pow(uR,total,p),p)
    return s,(depths,units)


def inert_tower(n,p,X,H,G,e,P):
    total=G.degree()
    u=1
    for g,mul in G.factor()[1]:
        assert mul==1
        ang,_=lifted_unit(n,p,g,e,P)
        u=u*ang%p
    assert total%2==0
    reg=regular_resultant(X,H,(X-1)*G,n,1)
    w=u*reg%p
    return chi(w,p)**(total//2),(total,u,reg,w)


def tower_census():
    a=54
    n=3**a
    assert strict_q3(n)
    found={}
    for p in primes_to(2000):
        if p in (2,3):
            continue
        X,H,G,e,P=hdata(n,p)
        if G.degree()==0:
            continue
        if p%3==1:
            sign,row=split_tower(n,p,a,X,H,G,e,P)
        else:
            sign,row=inert_tower(n,p,X,H,G,e,P)
        found[p]=sign,row
    assert found=={
        11:(-1,(2,6,1,6)),
        163:(1,([1,0],[131,38])),
        433:(1,([0,1],[235,201])),
        487:(1,([0,1],[449,235])),
        1459:(-1,([0,1],[168,210])),
    }
    print("inert and split tower census",found,flush=True)


def real_quadratic_controls():
    q=157
    assert strict_q3(q*q)
    found={}
    for p in (23066441,237266251):
        X,H,G,_,_=hdata(q*q,p)
        found[p]=singleton_probes(q,p,X,H,G)
    assert found=={
        23066441:(7057576,14434447,[10232241,9625495],[-1,-1]),
        237266251:(132975696,52576656,[63799403,209246730],[1,-1]),
    }
    print("real quadratic controls",found,flush=True)


if __name__=="__main__":
    parser=ArgumentParser(__doc__)
    parser.add_argument("--bound",type=int,default=1_000_000)
    args=parser.parse_args()
    assert 317<=args.bound<=1_000_000
    tower_census()
    real_quadratic_controls()
    prime_square_census(args.bound)
