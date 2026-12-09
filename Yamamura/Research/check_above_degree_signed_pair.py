#!/usr/bin/env python3
"""Independent exact gcd/resultant and period replay (requires python-flint)."""
from collections import Counter
from itertools import product
from math import isqrt

from flint import nmod_poly

Q, N, P = 109, 327**2, 213859
D, W = 3*Q*Q, 4
ROOTS = (168354, 129298)


def det(a):
    (b, c, d), (e, f, g), (h, i, j) = a
    return b*(f*j-g*i)-c*(e*j-g*h)+d*(e*i-f*h)


def prime(a):
    return a >= 2 and all(a % j for j in range(2, isqrt(a)+1))


def field_data():
    # Actual fraction-free multiplication in a cubic Gaussian-period basis.
    lab = {a:next(j for j in range(3) if pow(a,36,Q)==pow(6,36*j,Q))
           for a in range(1,Q)}
    cosets = [tuple(a for a in lab if lab[a]==j) for j in range(3)]
    assert [len(c) for c in cosets] == [36]*3
    assert lab[2]==0 and lab[3]==1 and lab[Q-1]==0
    tab = {}
    for a,b in product(range(3),repeat=2):
        c=Counter((u+v)%Q for u,v in product(cosets[a],cosets[b]))
        assert all(all(c[t]==c[cs[0]] for t in cs) for cs in cosets)
        tab[a,b]=[c[cs[0]]-c[0] for cs in cosets]
    def mul(v):
        return [[sum(v[i]*tab[i,j][k] for i in range(3))
                 for j in range(3)] for k in range(3)]
    def trace(v):
        a=mul(v)
        return sum(a[i][i] for i in range(3))
    assert det([[trace(tab[i,j]) for j in range(3)] for i in range(3)])==Q*Q
    assert abs(det(mul([-1,-1,0])))==32
    # Enumerate all homomorphisms from the period algebra to F_2. This
    # independently checks dyadic places and the beta_2 contrast.
    points=[]
    for z in product(range(2),repeat=3):
        if sum(z)%2!=1:
            continue
        if all((sum(x*y for x,y in zip(z,tab[i,j]))-z[i]*z[j])%2==0
               for i,j in tab):
            points.append(z)
    assert len(points)==3
    places = [next(z for z in points if (z[j]+z[(j+1)%3])%2==0)
              for j in range(3)]
    assert len(set(places))==3
    # q-free factor 3 is absorbed by the exact #465 multiplier.
    assert [(z[0]+z[1])%2 for z in places]==[0,1,1]

    wq=pow(W,N//Q,P)
    periods=[sum(pow(wq,a,P) for a in c)%P for c in cosets]
    assert periods==[84142,78801,50915]
    gamma=[(-periods[j]-periods[(j+1)%3])%P for j in range(3)]
    vals=[]
    labs=[]
    for z in ROOTS:
        zq=pow(z,D//Q,P)
        j=lab[next(i for i in range(1,Q) if pow(wq,i,P)==zq)]
        labs.append(j)
        vals.append(gamma[(j+2)%3]*pow(gamma[j],-1,P)%P)
    assert labs==[1,2]
    assert vals==[172932,184846]
    assert [pow(x,(P-1)//2,P) for x in vals]==[1,P-1]


def polylog_formula(p, m, omega, y):
    # omega lists the m-th roots modulo p^3.
    m3=p**3
    binomial=(sum(pow(1-om*y,p,m3) for om in omega)-m)%m3
    assert binomial%p==0
    args=[(1-om*y)%p for om in omega]
    sums=[0]*m
    for j in range(p-1,0,-1):
        c=pow(j,-2,p)
        sums=[(u*x+c)%p for u,x in zip(sums,args)]
    dl=sum(u*x for u,x in zip(sums,args))%p
    return (1-binomial//p-p*dl)%(p*p)


def polylog_controls():
    tested=0
    for p in range(5,80):
        if not prime(p):
            continue
        for d in range(2, min(p,14)):
            if (p-1)%d:
                continue
            n=(p-1)//d
            base=next(z for z in range(1,p)
                      if len({pow(z,j*(p-1)//d,p) for j in range(d)})==d)
            w=pow(base,((p-1)//d)*p*p,p**3)
            roots=[pow(w,j,p**3) for j in range(d)]
            assert pow(w,d,p**3)==1
            for y in (0,1,2,p-2,p-1):
                expected=(1+sum(pow(j,-1,p*p)*pow(y,d*j,p*p)
                                for j in range(1,n+1)))%(p*p)
                assert polylog_formula(p,d,roots,y)==expected
                tested+=1
    return tested


def polynomial_data():
    assert all(prime(a) for a in (3,Q,P))
    assert N==106929 and P==2*N+1 and N==3*D
    assert 6*2**16<=4*N<7*2**16
    assert pow(W,N,P)==1 and all(pow(W,N//j,P)!=1 for j in (3,Q))
    assert all(pow(z,D,P)==1 and all(pow(z,D//j,P)!=1 for j in (3,Q))
               for z in ROOTS)
    x=nmod_poly([0,1],P)
    f=nmod_poly([1]+[pow(j,-1,P) for j in range(1,N+1)],P)
    r=x**N-1
    g=r//(x-1)
    a,b=ROOTS
    pair=(x-a)*(x-b)
    assert g.gcd(f)==pair
    comp,rem=divmod(g,pair)
    assert not rem
    complement=int(comp.resultant(f)) # independent of the DFT certificate
    assert complement==47856
    powers=[pow(j,-1,P*P) for j in range(1,N+1)]
    u=[]
    for z in ROOTS:
        assert not f.derivative()(z)
        v=0
        for c in reversed(powers):
            v=(v*z+c)%(P*P)
        v=(v*z+1)%(P*P)
        assert v and v%P==0
        u.append(v//P)
    assert u==[201986,60269]
    for z,unit_at_z in zip(ROOTS,u):
        y=pow(z,(P+1)//4,P)
        assert y*y%P==z
        assert polylog_formula(P,2,[1,-1],y)==P*unit_at_z
    assert len(set(u))==2
    unit=complement*u[0]*u[1]%P
    assert unit==174388
    assert pow(unit,(P-1)//2,P)==P-1
    assert pow(complement,(P-1)//2,P)==P-1

    # This is a controlled perturbation of the constant, NOT actual F_N.
    # c changes F_N by 8 P c: all mod-8 and mod-P data stay fixed.
    p2=P*P
    npos=nneg=0
    first=None
    for c in range(P):
        u1,u2=[(x+8*c)%P for x in u]
        symbol=pow(complement*u1*u2%P,(P-1)//2,P)
        npos+=symbol==1
        nneg+=symbol==P-1
        if symbol==1 and first is None:
            first=c
    assert (npos,nneg)==((P-1)//2,(P-3)//2)
    assert first==2
    assert complement*(u[0]+16)*(u[1]+16)%P==91642**2%P==13234
    # Independent lifted checks on the first square-producing perturbation.
    y=nmod_poly([1+8*P*first]+powers,p2)
    assert all(int(y(z))//P==(x+8*first)%P for z,x in zip(ROOTS,u))
    print("gcd=2, cubic labels (1,2), unit=174388, square perturbation c=",first)


if __name__ == "__main__":
    field_data()
    polynomial_data()
    print("root-of-unity polylogarithm controls:",polylog_controls())
