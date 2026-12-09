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


def stable(c,g,m):
    D=monic(c,m)
    for _ in range(g+1):
        if len(D)==1:return D
        E=pgcd(D,compose_gap(D,g,m),m)
        if E==D:return D
        assert 0<len(E)<len(D)
        D=E
    raise AssertionError('degree descent')


def split_support(m,c):
    d=gcd(m,c); assert 1<d<m
    a=m
    while (q:=gcd(a,d))>1:a//=q
    if a==1:return [d] # same prime support, lower modulus
    assert gcd(a,m//a)==1
    return [a,m//a]


def periodic_moduli(c,g,R):
    todo=[R];out=[];visited=0
    while todo:
        m=todo.pop()
        if m==1:continue
        visited+=1
        try:D=stable(c,g,m)
        except Nonunit as e:
            todo.extend(split_support(m,e.c));continue
        if len(D)>1:out.append((m,D))
    return out,visited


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

def split_quadratic_orders(m,D,g):
    # Performance only: split according to possible fixed/inverse 2-cycles.
    # No primes are discarded, even if D is not squarefree.
    if len(D)!=3:return [m]
    todo=[m];out=[]
    while todo:
        q=todo.pop()
        try:
            for h in range(1,g+2,2):
                if (g-1)%h and (g+1)%h:continue
                nroot_factor([v%q for v in D],h,q)
            out.append(q)
        except Nonunit as e:todo.extend(split_support(q,e.c))
    return out


@lru_cache(None)
def factor_integer(n):
    # GNU factor proposes a factorization; the product and primality are
    # checked independently below, so probabilistic primality is not assumed.
    raw=subprocess.check_output(['factor',str(n)],text=True,timeout=20)
    a=tuple(map(int,raw.split(':',1)[1].split()))
    assert prod(a)==n and all(v>1 for v in a)
    return a


@lru_cache(None)
def prime_certificate(p):
    if p==2:return True
    assert p>2 and p%2
    a=factor_integer(p-1)
    assert all(prime_certificate(q) for q in set(a))
    for q in set(a):
        # Full-factorization form of Pocklington's criterion.
        for b in range(2,min(p,1000)):
            if pow(b,p-1,p)==1 and gcd(pow(b,(p-1)//q,p)-1,p)==1:break
        else:raise AssertionError(('no certificate',p,q))
    return True


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--max-gap',type=int,default=18);args=ap.parse_args()
    totals=[0,0,0,0,0];start=time.monotonic()
    for g in range(2,args.max_gap+1,2):
        c=coefficients(g);P=sp.Poly.from_list(list(reversed(c)),X)
        Q=sp.Poly.from_dict({(j*g,):v for j,v in enumerate(c)},X)
        U=Q.to_field().rem(P.to_field()).clear_denoms(convert=True)[1]
        R=abs(int(P.resultant(U)));assert R
        R=strip_small(R,g)
        out,visited=periodic_moduli(c,g,R)
        ps=set()
        for m,D in out:
            for q in split_quadratic_orders(m,D,g):
                factors=factor_integer(q)
                assert all(prime_certificate(p) for p in set(factors))
                ps.update(factors)
        candidates=[];collisions=[];checks=0
        for p in sorted(ps):
            n=p-g
            if n<=1:continue
            D=stable(c,g,p);assert len(D)>1
            E=nroot_factor(D,n,p)
            if len(E)==1:continue
            F=compressed_critical(g,p,E)
            if n<100000:
                assert F==direct_critical(n,p,E);checks+=1
            candidates.append((p,len(E)-1,isqrt(n)**2==n))
            if len(F)>1:collisions.append((p,F))
        totals=[a+b for a,b in zip(totals,[visited,len(ps),len(candidates),checks,len(collisions)])]
        print('gap',g,'bits',R.bit_length(),'visited',visited,'primes',sorted(ps),'root candidates',candidates,'direct',checks,'collisions',collisions,flush=True)
    print('TOTAL modular nodes, certified primes, nonidentity candidate primes, direct controls, collisions:',totals,'seconds',round(time.monotonic()-start,2),flush=True)
    controls=positive=0
    for g in range(2,21,2):
        c=coefficients(g)
        for p in range(g+3,102,2):
            if any(p%k==0 for k in range(2,isqrt(p)+1)):continue
            n=p-g; F=[1]+[pow(k,-1,p) for k in range(1,n+1)]
            direct=pgcd(pgcd([1]*n,F,p),F[::-1],p)
            D=stable(c,g,p)
            E=nroot_factor(D,n,p) if len(D)>1 else [1]
            got=compressed_critical(g,p,E) if len(E)>1 else [1]
            assert got==direct,(g,p,got,direct)
            controls+=1;positive+=len(got)>1
    p,g=41,20;D=stable(coefficients(g),g,p)
    E=nroot_factor(D,p-g,p)
    assert compressed_critical(g,p,E)==[1,11,1]
    print('Independent full-degree gcd controls',controls,'positive',positive,'including n=21,p=41 (known #91/#180)',flush=True)

if __name__=='__main__': main()
