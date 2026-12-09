#!/usr/bin/env python3
"""Exact finite squareclass-rank certificates; not an exhaustive degree search."""
from math import prod, isqrt
import sys

def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))

def roots(p):
    return [r for r in range(p) if (3*r**3+4*r*r+6*r+12)%p==0]

def sign_bit(x,p):
    x%=p
    if not x:return None
    y=pow(x,(p-1)//2,p)
    assert y in (1,p-1)
    return int(y==p-1)

def bits(values,p):
    s=[sign_bit(v,p) for v in values]
    return None if None in s else sum(v<<i for i,v in enumerate(s))

def extend(basis,m):
    if m is None:return False
    for x in basis:m=min(m,m^x)
    if not m:return False
    basis.append(m);basis.sort(reverse=True)
    return True

def constants(b,p,r):
    def C(perm):
        return 3*prod(1-pow(r[i],b*b,p)*pow(r[perm[i]],4*b,p)*pow(r[perm[perm[i]]],4,p) for i in range(3))%p
    return [C(t) for t in [(0,1,2),(1,2,0),(2,0,1),(0,2,1),(2,1,0),(1,0,2)]]

def main(B=1001,P=1000):
    ps=[(p,roots(p)) for p in range(11,P+1) if p!=73 and prime(p)]
    ps=[(p,r) for p,r in ps if len(r)==3]
    failures=[]; maxp=0; count=0
    for b in range(1,B+1,2):
        three=[]; two=[]; cert3=[]; cert2=[]
        for p,r in ps:
            c=constants(b,p,r)
            for v in [c[:3],[c[0],c[2],c[1]]]:
                if extend(three,bits(v,p)):cert3.append((p,v))
            for t in c[3:]:
                if extend(two,bits([c[0],t],p)):cert2.append((p,[c[0],t]))
            if len(three)==(2 if b==1 else 3) and len(two)==2:break
        if len(three)!=(2 if b==1 else 3) or len(two)!=2:
            failures.append((b,len(three),len(two)));continue
        maxp=max(maxp,*(p for p,v in cert3+cert2)); count+=len(cert3)+len(cert2)
        if b<=15:print(b,cert3,cert2)
    print('split primes',len(ps),'shifts',(B+1)//2,'rank failures',failures,'certificate rows',count,'max used prime',maxp)
    assert not failures

def cubic_controls():
    from sympy import Poly, symbols
    x=symbols('x'); count=0
    for p in [11,13,17,19,23,29,31,37,41,43,47,53]:
        Q=Poly(3*x**3+4*x**2+6*x+12,x,modulus=p)
        if not Q.is_irreducible:continue
        def xp(n):
            u=Poly(1,x,modulus=p);v=Poly(x,x,modulus=p)
            while n:
                if n&1:u=(u*v).rem(Q)
                v=(v*v).rem(Q);n//=2
            return u
        for b in range(1,16,2):
            for j in range(1,7):
                n=(2*p**j+b)**2
                u=Poly(1,x,modulus=p)-xp(n)
                direct=3*int(Q.resultant(u))*pow(3,-u.degree(),p)%p if not u.is_zero else 0
                k=j%3; v=Poly(3,x,modulus=p)
                for i in range(3):
                    v=(v*(Poly(1,x,modulus=p)-xp((b*b+4*b*p**k+4*p**(2*k%3))*p**i))).rem(Q)
                assert v.degree()<=0 and int(v.nth(0))%p==direct
                count+=1
    print(count,'irreducible cubic norm controls')

if __name__=='__main__':
    main(*map(int,sys.argv[1:]))
    cubic_controls()
