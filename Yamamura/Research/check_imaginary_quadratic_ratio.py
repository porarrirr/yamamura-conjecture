#!/usr/bin/env python3
"""Exact dyadic period products and marked actual harmonic example."""
from math import isqrt
from random import Random
from time import monotonic

from flint import nmod_poly
from sympy import primerange


def q3(n):
    M = 1 << (n.bit_length()-1)
    return 3*M < 2*n and 4*n < 7*M


def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))


def char(a,p):
    v = pow(a%p,(p-1)//2,p)
    return -1 if v==p-1 else v


def phi_power(q,j,p):
    s = q**(j-1)
    return nmod_poly([int(i%s==0) for i in range((q-1)*s+1)],p)


def model_mod8(n,d):
    assert q3(n)
    M = 1 << (n.bit_length()-1)
    w = M//4
    a = [0]*d
    for e,c in ((0,1),(-2,2),(2,-2),(-3,4),(-1,4),(1,4)):
        a[(w*e)%d] += c
    return [c%8 for c in a]


def literal_mod8(n,d):
    M = 1 << (n.bit_length()-1)
    a = [0]*d
    a[-M%d] = M%8
    for i in range(1,n+1):
        v = i & -i
        a[(i-M)%d] = (a[(i-M)%d]+(M//v)*pow(i//v,-1,8))%8
    return a


def apply_exponent(a,d,k):
    out = [0]*d
    for i,c in enumerate(a):
        out[i*k%d] = c
    return nmod_poly(out,8)


def exact_relative_product(q,n):
    d=q*q
    C=phi_power(q,2,8)
    a=model_mod8(n,d)
    w=nmod_poly([1],8)
    for t in range(q):
        w = (w*apply_exponent(a,d,1+t*q))%C
    assert w==5
    return int(w[0])


def exact_lower_product(q,n):
    C=phi_power(q,1,8)
    a=model_mod8(n,q)
    out=[]
    for sign in (-1,1):
        v=nmod_poly([1],8)
        for k in range(1,q):
            if char(k,q)==sign:
                v=(v*apply_exponent(a,q,k))%C
        c=7 if char(2,q)==char(3,q) else 3
        assert v==c
        out.append(int(v[0]))
    return tuple(out)


def upper_symbolic(q):
    """Direct multiplication in the formal X,H Laurent ring mod 8,
    then reduce H at a primitive qth root. No large conductors used."""
    out={(0,0):1}
    for j in range(q):
        nxt={}
        for (a,b),v in out.items():
            for e,c in ((0,1),(-2,2),(2,-2),(-3,4),(-1,4),(1,4)):
                u=(a+e,(b+j*e)%q)
                nxt[u]=(nxt.get(u,0)+v*c)%8
        out={k:v for k,v in nxt.items() if v}
    D=set(a for a,b in out)
    assert all((out.get((a,b),0)-out.get((a,q-1),0))%8 ==
               (5 if (a,b)==(0,0) else 0)
               for a in D|{0} for b in range(q-1))


def dyadic_controls():
    count=0
    for q in primerange(7,101):
        if q%4!=3:
            continue
        n=next(q*q*m for m in range(1,101,2) if q3(q*q*m))
        for d in (q,q*q):
            assert model_mod8(n,d)==literal_mod8(n,d)
            count+=1
        low=exact_lower_product(q,n)
        u=exact_relative_product(q,n)
        assert all((-u*v)%8==(5 if q%24 in (19,23) else 1) for v in low)
    for q in (5,7,11,19,23,29,47,167,239):
        upper_symbolic(q)
    for q in (167,239,647):
        n=q*q
        assert q3(n)
        assert exact_lower_product(q,n)==(7,7)
    n=239**4
    assert q3(n)
    assert exact_lower_product(239,n)==(7,7)
    assert (-7*5**3)%8==5
    print("literal dyadic controls",count,"and nine symbolic relative fibres")
    print("both projected residues 5 at 167²,239²,647²,239⁴")


def controls_mod8_products():
    rng=Random(2395737)
    for _ in range(128):
        U=[(rng.randrange(8),rng.randrange(8)) for _ in range(rng.randrange(32))]
        z=1
        for a,b in U:
            z=z*(1+2*a+4*b)%8
        W=sum(a*c for i,(a,b) in enumerate(U) for c,d in U[i+1:])
        assert z==(1+2*sum(a for a,b in U)+4*(sum(b for a,b in U)+W))%8


def actual_lift(q,p,r,u0=249,u1=17):
    n=q*q
    assert prime(q) and prime(p) and pow(r,q,p)==1 and r!=1
    P=1
    while P*p<=n:
        P*=p
    pp=p*p
    a=[P%pp]
    for i in range(1,n+1):
        j,v=i,1
        while j%p==0:
            j//=p
            v*=p
        a.append((P//v)*pow(j,-1,pp)%pp)
    X=nmod_poly([0,1],p)
    F=nmod_poly(a,p)
    G=nmod_poly([1]*n,p)
    assert F.gcd(G)==X-r
    y=pow(r,p,pp)
    assert y%p==r and pow(y,q,pp)==1
    h=0
    for z in reversed(a):
        h=(h*y+z)%pp
    powy=1
    g=0
    for z in a:
        g=(g+z*powy)%pp
        powy=powy*y%pp
    assert h==g and h%p==0 and h!=0
    tau=sum(char(j,q)*pow(r,j,p) for j in range(1,q))%p
    assert tau*tau%p==(-q)%p
    u=(u0+u1*tau)*pow(2,-1,p)%p
    ubar=(u0-u1*tau)*pow(2,-1,p)%p
    assert u*ubar%p==pow(2,15,p)
    return y,h//p,tau,u,char(u,p),char(ubar,p),char(tau,p)


if __name__=="__main__":
    t=monotonic()
    dyadic_controls()
    controls_mod8_products()
    q=239
    assert 249**2+q*17**2==4*2**15
    assert actual_lift(q,479,105)==(139494,259,146,168,1,1,1)
    assert actual_lift(q,5737,2993)==(10817238,3703,2316,5468,-1,-1,-1)
    # Synthetic failures of "odd imaginary ideal implies odd rational
    # norm", with the same dyadic and degree-prime signatures.
    assert char(13,q)==-1 and char(-3,q)==-1
    assert 13%8==(-3)%8==5
    print("239² private root 2993 at 5737, lifted digit 3703; both 2-unit probes marked")
    print("exact replay seconds",round(monotonic()-t,2))
