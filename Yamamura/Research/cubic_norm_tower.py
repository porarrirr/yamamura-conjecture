"""Exact cubic cyclotomic norm and gcd certificates. Python 3.13.5.
Run: python3 Yamamura/Research/cubic_norm_tower.py
Independent comparison requires SymPy 1.14.0.
"""
import math
import time
from random import Random

def red(a,t):
    h=3**(t-1); d=3*h
    c=[0]*d
    for i,v in enumerate(a): c[i%d]+=v
    for i in range(h):
        c[i]-=c[2*h+i]; c[h+i]-=c[2*h+i]
    return c[:2*h]

def mul(a,b,t):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: c[i+j]+=x*y
    return red(c,t)

def shift(a,k,t): return red([0]*k+a,t)
def cube(a,t): return mul(mul(a,a,t),a,t)

def norm(a,t):
    a=red(a,t)
    while t>1:
        A,B,C=[a[r::3] for r in range(3)]
        t-=1
        terms=[cube(A,t),shift(cube(B,t),1,t),shift(cube(C,t),2,t),
               shift(mul(mul(A,B,t),C,t),1,t)]
        a=[x+y+z-3*w for x,y,z,w in zip(*terms)]
    x,y=a
    return x*x-x*y+y*y

def strip(g,L):
    if not g: return 0
    while (h:=math.gcd(g,L))>1: g//=h
    return g

def check_block(a,t):
    n=3**a; L=math.lcm(*range(1,n+1)); step=3**(a-t); M=n//step
    A=norm([L]+[L//(step*h) for h in range(1,M+1)],t)
    B=norm([L//(1+step*h) for h in range(M)],t)
    assert strip(math.gcd(A,B),L)==1,(a,t)
    print('block',a,t,A.bit_length(),B.bit_length(),flush=True)

def check_independent():
    import sympy as sp
    X=sp.Symbol('X'); rng=Random(729); count=0
    for t in range(1,5):
        h=3**(t-1); phi=X**(2*h)+X**h+1
        for _ in range(8):
            a=[rng.randrange(-20,21) for _ in range(3*h+5)]
            expected=int(sp.resultant(phi,sum(v*X**i for i,v in enumerate(a)),X))
            assert norm(a,t)==expected,(t,a)
            count+=1
    print('Independent signed polynomial norms:',count)

def check_private(a):
    n=3**a; L=math.lcm(*range(1,n+1)); coeff=[L]+[L//k for k in range(1,n+1)]
    R=[norm(coeff,j) for j in range(1,a+1)]
    assert all(v>0 for v in R)
    S=[strip(v,L) for v in R]
    for i,v in enumerate(S):
        others=math.prod(S[:i]+S[i+1:])
        assert math.gcd(v,others)==1,(a,i,'collision')
        assert math.isqrt(v)**2!=v,(a,i,'square')
    P=math.prod(R)
    assert math.isqrt(P)**2!=P
    print('Private nonsquare cofactors:',n,[v.bit_length() for v in S])

if __name__=='__main__':
    start=time.monotonic()
    check_independent()
    for a,t in [(3,2),(4,3),(5,3),(5,4),(6,4),(6,5),(7,4),(7,5),(7,6)]:
        check_block(a,t)
    for a in [5,6]: check_private(a)
    print('elapsed seconds:',time.monotonic()-start)
