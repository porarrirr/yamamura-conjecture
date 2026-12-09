"""Exact reciprocal exclusion for prime-square degrees, even gaps 20..50."""
from functools import lru_cache
from math import gcd, lcm, prod
import sympy as sp
X = sp.Symbol('X')

@lru_cache(None)
def certify_prime(p):
    if p == 2:
        return
    assert p > 2 and p % 2
    factors = sp.factorint(p-1)
    assert prod(int(q)**a for q, a in factors.items()) == p-1
    for q in factors:
        q = int(q)
        certify_prime(q)
        assert any(pow(b,p-1,p)==1 and gcd(pow(b,(p-1)//q,p)-1,p)==1
                   for b in range(2,1000))

def candidates(g):
    out = set()
    for f in range(1,g+1):
        if f % 2 and f > g//2:
            continue
        v = int(sp.cyclotomic_poly(f,X).subs(X,g))
        factors = sp.factorint(v)
        assert prod(int(q)**a for q,a in factors.items()) == v
        for q in factors:
            q = int(q)
            certify_prime(q)
            if q > 2 and gcd(q,g)==1:
                assert pow(g,f,q)==1
                out.add(q)
    return sorted(out)

def reflection(g):
    L = lcm(*range(1,g))
    a = [L]+[L//k+L//(g-k) for k in range(1,g)]+[L]
    d = gcd(*a)
    return [c//d for c in a]

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def rem(a,b,p):
    a = trim([c%p for c in a]); b = trim([c%p for c in b])
    u = pow(b[-1],-1,p)
    while len(a)>=len(b):
        k = len(a)-len(b); c = a[-1]*u%p
        for j,t in enumerate(b):
            a[j+k]=(a[j+k]-c*t)%p
        trim(a)
    return a

def pgcd(a,b,p):
    while b:
        a,b=b,rem(a,b,p)
    u=pow(a[-1],-1,p)
    return [c*u%p for c in a]

def mul(a,b,h,p):
    if not a or not b:
        return []
    c=[0]*(len(a)+len(b)-1)
    for i,t in enumerate(a):
        for j,u in enumerate(b):
            c[i+j]=(c[i+j]+t*u)%p
    return rem(c,h,p)

def power(a,k,h,p):
    a=rem(a,h,p); v=rem([1],h,p)
    while k:
        if k&1:
            v=mul(v,a,h,p)
        k//=2
        if k:
            a=mul(a,a,h,p)
    return v

def sub1(a,p):
    a=a[:] or [0]; a[0]=(a[0]-1)%p
    return trim(a)

def mr_witness(p,b):
    if not 1<b<p:
        return False
    d=p-1; t=0
    while d%2==0:
        d//=2; t+=1
    x=pow(b,d,p)
    if x in (1,p-1):
        return False
    for _ in range(t-1):
        x=x*x%p
        if x==p-1:
            return False
    return True

def direct_controls():
    count=0
    for g in range(20,51,2):
        for q in (3,5,7,11,13,17,19):
            n=q*q; p=n+g
            if not sp.isprime(p):
                continue
            F=sp.Poly.from_list([pow(k,-1,p) for k in range(n,0,-1)]+[1],X,modulus=p)
            Frev=sp.Poly.from_list(list(reversed(F.all_coeffs())),X,modulus=p)
            G=sp.Poly.from_list([1]*n,X,modulus=p)
            assert F.gcd(Frev).gcd(G).degree()==0
            P=sp.Poly.from_list(reflection(g)[::-1],X,modulus=p)
            assert P.gcd(G).degree()==0
            count+=1
    # Positive control outside prime-square hypothesis, from #187/#193.
    n,p=21,41
    F=sp.Poly.from_list([pow(k,-1,p) for k in range(n,0,-1)]+[1],X,modulus=p)
    Frev=sp.Poly.from_list(list(reversed(F.all_coeffs())),X,modulus=p)
    G=sp.Poly.from_list([1]*n,X,modulus=p)
    assert F.gcd(Frev).gcd(G)==sp.Poly(X**2+11*X+1,X,modulus=p)
    return count

def main():
    total=[0,0,0]; identity=[]
    for g in range(20,51,2):
        qs=candidates(g); P=reflection(g); count=[0,0,0]
        for q in qs:
            p=q*q+g; count[0]+=1
            if any(mr_witness(p,b) for b in range(2,100)):
                count[1]+=1; continue
            D=pgcd(P,sub1(power([0,1],q*q,P,p),p),p)
            if D==[p-1,1]:
                identity.append((g,q,p)); D=[1]
            assert D==[1],(g,q,p,D)
            count[2]+=1
        print(g,*count)
        total=[a+b for a,b in zip(total,count)]
    assert total==[952,826,126]
    assert identity==[(48,5,73)]
    print('PASS',total,'prime certificate nodes',certify_prime.cache_info().currsize,
          'identity-only',identity,'independent controls',direct_controls())

if __name__=='__main__':
    main()
