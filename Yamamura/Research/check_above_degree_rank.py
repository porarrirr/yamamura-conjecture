#!/usr/bin/env python3
"""Full exact packet parity cutoff at n=9*1709^2; SymPy and C++17/GMP."""
from math import gcd, isqrt
from subprocess import check_output
from sys import argv
from sympy import Matrix, Poly, Symbol, divisors, factorint, isprime, sieve

X=Symbol("X")
Q=1709
A=9
N=A*Q*Q
B=isqrt(N)
DS=divisors(Q-1)
ORDER={a:next(d for d in DS if pow(a,d,Q)==1) for a in range(1,Q)}
G=Poly(sum(X**i for i in range(9)),X)


def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(a,b):
    x,y=a
    z,t=b
    return x*z-y*t,x*t+y*z-y*t
def sc(a,j):return j*a[0],j*a[1]
def cub(a):return mul(mul(a,a),a)
def quad_norm(a):
    x,y=a
    return x*x-x*y+y*y


def packet0_cubic(c):
    low=(sum(c[::3])-sum(c[2::3]),sum(c[1::3])-sum(c[2::3]))
    u,v,w=[(c[i]-c[i+6],c[i+3]-c[i+6]) for i in range(3)]
    t=add(add(cub(u),mul((0,1),cub(v))),mul((-1,-1),cub(w)))
    t=sub(t,sc(mul((0,1),mul(u,mul(v,w))),3))
    return quad_norm(low)*quad_norm(t)


def geom(a,n,p):
    return (pow(a,n,p)-1)*pow(a-1,-1,p)%p


def chars(p):
    a=(-2)%p
    b=pow(a,9,p)
    vals=[geom(a,9,p),geom(b,Q,p),geom(pow(b,Q,p),Q,p)]
    assert all(vals)
    return tuple(0 if pow(v,(p-1)//2,p)==1 else 1 for v in vals)


def folded_base(p,w,e,t):
    m=p**t
    co=[0]*9
    co[0]=w%m
    for k in range(min(t,e+1)):
        d,inc=p**(e-k),p**k
        for u in range(1,N//d+1):
            if u%p:co[d*u%9]=(co[d*u%9]+inc*pow(u,-1,m))%m
    return co


def small_packets():
    actual=[]
    base=[]
    for p in sieve.primerange(2,B+1):
        e,w=0,1
        while w*p<=N:e,w=e+1,w*p
        b=N//w
        if p==Q:
            K=Poly.from_list([pow(u,-1,p) for u in range(b,0,-1)],X,modulus=p)
            assert K.gcd(Poly(X**9-1,X,modulus=p)).degree()==0
        elif ORDER[p%Q]%2 and ORDER[p%Q]<b:
            # Exact geometric sum modulo H_b/X; its constant is 1.
            f=Poly.from_list([pow(u,-1,p) for u in range(b,0,-1)],X,modulus=p)
            for j in [1,2]:
                d=ORDER[p%Q]
                if j==2 and pow(p,d,Q*Q)!=1:d*=Q
                if d>=b:continue
                one=Poly(1,X,modulus=p)
                z=Poly(X**(9*Q**(j-1)),X,modulus=p)%f
                pw=one
                t=one
                h=0*one
                i=Q
                while i:
                    if i&1:h,pw=(h+pw*t)%f,pw*z%f
                    t,z=(t+z*t)%f,z*z%f
                    i//=2
                assert f.gcd(h).degree()==0
                actual.append((p,j,d))
        for t in range(1,5):
            co=folded_base(p,w,e,t)
            m=p**t
            r=packet0_cubic(co)%m
            if p in (19,59,227):
                H=Poly.from_list(co[::-1],X)
                cols=[(Poly(X**i,X)*H)%G for i in range(8)]
                D=Matrix([[c.nth(i) for c in cols] for i in range(8)])
                assert int(D.det())%m==r==int(G.resultant(H))%m
            if r:
                assert (t-1)%2==0
                if t>1:base.append((p,t-1,r))
                break
        else:
            raise AssertionError(("unresolved base lift",p))
    assert base==[(19,2,2166)] and len(actual)==3
    return actual,base


def base_above_square_root():
    # L_b times H_b(X), folded modulo X^9-1.
    L=1
    c=[0]*9
    cnt=0
    for b in range(1,N//(B+1)+1):
        d=b//gcd(L,b)
        L*=d
        c=[d*v for v in c]
        c[b%9]+=L//b
        D=packet0_cubic(c)
        assert D>0
        if b<=30 or b in (197,1281,5126):
            assert D==int(G.resultant(Poly.from_list(c[::-1],X)))
        lo=max(N//(b+1)+1,B+1)
        hi=N//b+1
        for p in sieve.primerange(lo,hi):
            assert D%p
            cnt+=1
    assert cnt==1_640_545
    return cnt


def upper_above_square_root():
    # If lifting the order does not multiply it by Q, p is a
    # Teichmuller representative mod Q^2 of its residue mod Q.
    for a,h in ORDER.items():
        if h%2==0:
            continue
        r=pow(a,Q,Q*Q)
        assert r%Q==a and pow(r,h,Q*Q)==1
        for p in range(r,N//(h+1)+1,Q*Q):
            assert p<=B or not isprime(p)
    # If the order is multiplied by Q, positivity of the band budget
    # and h odd imply h=1 (3Q already exceeds the maximal b here).
    assert N//(B+1)<3*Q
    for p in range(Q+1,N//(Q+1)+1,Q):
        assert p<=B or not isprime(p)
    return True


def main(binary):
    assert N==5127**2 and isprime(Q)
    assert 6*2**24<=4*N<7*2**24
    data=small_packets()
    cnt=base_above_square_root()
    assert upper_above_square_root()
    output=check_output([binary],text=True).splitlines()
    assert output==["singular 20509 1281 1 1","singular 133303 197 1 1",
                    "exact lower candidate gcds 3741 singular 2"]
    for p,row in [(59,(0,1,0)),(227,(0,0,1)),(8762051,(1,1,0))]:
        assert isprime(p)
        e,w=0,1
        while w*p<=N:e,w=e+1,w*p
        assert e>=1 and 2*w<=N<3*w and chars(p)==row
    # Only the lower column may change upon removing odd rows <=N.
    # Neither possible lower prime can change that column at probe 59.
    assert all(pow(p%59,29,59)==1 for p in [20509,133303])
    for u in (0,1):
        for v in (0,1):
            r=[(0,1,0),(0,u,1),(1,v,0)]
            assert all(any(sum(x[i] for i in range(3) if m>>i&1)%2
                           for x in r) for m in range(1,8))
    print(data, cnt, *output, sep="\n")
    print("Three independent odd-valuation rows occur strictly above",N)


if __name__=="__main__":
    main(argv[1])
