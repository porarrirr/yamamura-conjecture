"""Exact fixed-gap reciprocal critical-root exclusion. Python + SymPy."""
import argparse
from math import gcd, lcm, isqrt, prod
from functools import lru_cache
import subprocess
import time
import sympy as sp
X = sp.Symbol('X')


def coefficients(g):
    L = lcm(*range(1, g))
    c = [L] + [L//k + L//(g-k) for k in range(1,g)] + [L]
    z = gcd(*c)
    return [a//z for a in c]


def trim(a):
    while a and not a[-1]: a.pop()
    return a


class Nonunit(Exception):
    def __init__(self, c): self.c = c


def monic(a, m):
    a = trim([c % m for c in a])
    if not a: return a
    d = gcd(a[-1], m)
    if d != 1: raise Nonunit(a[-1])
    z = pow(a[-1], -1, m)
    return [c*z % m for c in a]


def rem(a, b, m):
    a = trim([c % m for c in a])
    assert b and b[-1] == 1
    while len(a) >= len(b):
        s = len(a)-len(b); c = a[-1]
        for j, x in enumerate(b): a[j+s] = (a[j+s]-c*x) % m
        trim(a)
    return a


def pgcd(a,b,m):
    a,b=monic(a,m),monic(b,m)
    while b:
        a,b=b,monic(rem(a,b,m),m)
    return a


def mm(a,b,h,m):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%m
    return rem(c,h,m)


def power(a,k,h,m):
    v=rem([1],h,m); a=rem(a,h,m)
    while k:
        if k&1:v=mm(v,a,h,m)
        k//=2
        if k:a=mm(a,a,h,m)
    return v


def compose_gap(D,g,m):
    # D(X^g) modulo D(X).
    z=power([0,1],g,D,m);v=[]
    for a in reversed(D):
        v=mm(v,z,D,m)
        if not v:v=[0]
        v[0]=(v[0]+a)%m;trim(v)
    return v


def split_support(m,c):
    d=gcd(m,c); assert 1<d<m
    a=m
    while (q:=gcd(a,d))>1:a//=q
    if a==1:return [d] # same prime support, lower modulus
    assert gcd(a,m//a)==1
    return [a,m//a]


def strip_small(R,g):
    for k in range(2,g+1):
        while (d:=gcd(R,k))>1:R//=d
    return R


def direct_critical(n,p,D):
    z=rem([1],D,p);F=z[:]
    for k in range(1,n+1):
        z=mm(z,[0,1],D,p)
        if len(F)<len(z):F+= [0]*(len(z)-len(F))
        a=pow(k,-1,p)
        for i,v in enumerate(z):F[i]=(F[i]+a*v)%p
        trim(F)
    return pgcd(D,F,p)


def compressed_critical(g,p,D):
    # The integral finite logarithm polynomial (1-X^p-(1-X)^p)/p
    # reduces to sum_{k=1}^{p-1} X^k/k. Evaluate in an arbitrary
    # monic lift of D modulo p^2 and divide coefficients by p.
    q=p*p
    U=power([0,1],p,D,q);V=power([1,-1],p,D,q)
    num=[0]*(len(D)-1);num[0]=1
    for a in (U,V):
        for j,v in enumerate(a):num[j]=(num[j]-v)%q
    assert all(v%p==0 for v in num)
    F=trim([v//p for v in num])
    tail=rem([1]+[pow(g-k,-1,p) for k in range(1,g)],D,p)
    F += [0]*max(0,len(tail)-len(F))
    for j,v in enumerate(tail):F[j]=(F[j]+v)%p
    return pgcd(D,trim(F),p)


def nroot_factor(D,n,p):
    v=power([0,1],n,D,p) or [0];v[0]=(v[0]-1)%p
    E=pgcd(D,v,p)
    if sum(E)%p==0:
        # Exact division by X-1; X^n-1 squarefree because n<p.
        c=[];z=0
        for a in reversed(E[1:]):z=(z+a)%p;c.append(z)
        E=list(reversed(c)); assert E and E[-1]==1
    return E


# Arithmetic helpers above adapted from PR #187, with scope limited below.
def inverse_filter(D,g,m):
    d=len(D)-1
    if d<2:return [1]
    K=lcm(*(g**j+1 for j in range(1,d//2+1)))
    v=power([0,1],K,D,m) or [0]
    v[0]=(v[0]-1)%m
    E=pgcd(D,v,m)
    while len(E)>1 and sum(E)%m==0:
        q=[];z=0
        for a in reversed(E[1:]):
            z=(z+a)%m;q.append(z)
        E=q[::-1]
    return E

def inverse_descent(c,g,m):
    D=monic(c,m)
    while len(D)>1:
        E=inverse_filter(pgcd(D,compose_gap(D,g,m),m),g,m)
        if E==D:return D
        assert 0<len(E)<len(D)
        D=E
    return D

def inverse_support(g):
    c=coefficients(g)
    P=sp.Poly.from_list(c[::-1],X)
    Q=sp.Poly.from_dict({(j*g,):v for j,v in enumerate(c)},X)
    U=Q.to_field().rem(P.to_field()).clear_denoms(convert=True)[1]
    R=abs(int(P.resultant(U)));assert R
    todo=[strip_small(R,g)];out=[];vis=0
    while todo:
        m=todo.pop()
        if m==1:continue
        vis+=1
        try:D=inverse_descent(c,g,m)
        except Nonunit as e:
            todo.extend(split_support(m,e.c));continue
        if len(D)>1:out.append((m,D))
    print('inverse support',g,vis,[(m,len(D)-1) for m,D in out])
    return out

@lru_cache(None)
def cert(p):
    if p==2:return True
    assert p>2 and p%2
    f=sp.factorint(p-1)
    assert prod(q**a for q,a in f.items())==p-1
    for q in f:
        assert cert(int(q))
        assert any(pow(b,p-1,p)==1 and gcd(pow(b,(p-1)//q,p)-1,p)==1
                   for b in range(2,1000))
    return True

def main():
    g=20
    out=inverse_support(g)
    ps=[41,271,1933,36293,47177509,16450368619,
        114861672249116530511641788029805218377979143447]
    assert sorted(m for m,D in out)==[41,prod(ps[1:])]
    assert all(cert(p) for p in ps)
    coll=[];nonempty=[]
    for p in ps:
        n=p-g
        D=inverse_descent(coefficients(g),g,p)
        if len(D)<=1:continue
        E=nroot_factor(D,n,p)
        if len(E)<=1:continue
        nonempty.append(p)
        F=compressed_critical(g,p,E)
        if len(F)>1:coll.append((p,n,F))
    assert nonempty==[41,36293,16450368619]
    assert coll==[(41,21,[1,11,1])]
    assert power([0,1],7,[1,11,1],41)==[1] and 41%7==6
    print('PASS',len(ps),cert.cache_info().currsize,nonempty,coll)

if __name__=='__main__':main()
