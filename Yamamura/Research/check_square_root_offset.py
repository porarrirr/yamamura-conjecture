"""Replay square-root-offset formulas using only Python 3.13 stdlib."""
from math import isqrt

def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))

def ring(p, m):
    # H_m monic, coefficients m/(i+1), ascending order
    r = m-1
    f = [m*pow(i+1,-1,p)%p for i in range(r)]
    one = (1,)+(0,)*(r-1)
    zero = (0,)*r
    x = tuple((-f[0])%p for _ in range(1)) if r == 1 else (0,1)+(0,)*(r-2)
    def add(a,b):
        return tuple((u+v)%p for u,v in zip(a,b))
    def sub(a,b):
        return tuple((u-v)%p for u,v in zip(a,b))
    def mul(a,b):
        c=[0]*(2*r-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                c[i+j]=(c[i+j]+u*v)%p
        for i in range(2*r-2,r-1,-1):
            for j,v in enumerate(f):
                c[i-r+j]=(c[i-r+j]-c[i]*v)%p
        return tuple(c[:r])
    def xp(n):
        a,b=one,x
        while n:
            if n&1: a=mul(a,b)
            b=mul(b,b); n//=2
        return a
    def geom(n):
        # Independently compute 1+x+...+x^(n-1) by block doubling.
        a,b,c,d=one,zero,x,one
        while n:
            if n&1: b=add(b,mul(a,d)); a=mul(a,c)
            d=add(d,mul(c,d)); c=mul(c,c); n//=2
        return b
    def mat(a):
        cols=[mul(a,tuple(int(i==j) for i in range(r))) for j in range(r)]
        return [list(row) for row in zip(*cols)]
    return one,x,sub,mul,xp,geom,mat

def det(a,p):
    a=[row[:] for row in a]; out=1
    for i in range(len(a)):
        j=next((j for j in range(i,len(a)) if a[j][i]%p),None)
        if j is None: return 0
        if j!=i: a[i],a[j]=a[j],a[i]; out=-out
        t=a[i][i]%p; out=out*t%p
        for j in range(i+1,len(a)):
            c=a[j][i]*pow(t,-1,p)%p
            if c:
                for k in range(i+1,len(a)):
                    a[j][k]=(a[j][k]-c*a[i][k])%p
                a[j][i]=0
    return out%p

def leg(a,p):
    return {0:0,1:1,p-1:-1}[pow(a%p,(p-1)//2,p)]

def trace(u,p):
    # Trace of roots of T^2+3T+12, using doubling.
    def pair(k):
        if not k: return 2%p,-3%p
        a,b=pair(k//2); q=pow(12,k//2,p)
        c=(a*a-2*q)%p
        d=(a*b+3*q)%p
        return (d,(b*b-24*q)%p) if k%2 else (c,d)
    return pair(u)[0]

def third(h,p):
    u,w=(h-2)**2,(h+2)**2
    A=((pow(3,u,p)+1)*pow(2,u,p)-trace(u,p))%p
    B=((pow(3,w,p)+pow(3,8*h,p))*pow(2,w,p)-pow(3,4*h,p)*trace(w,p))%p
    return u,w,A,B

def kron(a,b):
    return [[u*v for u in row for v in row2] for row in a for row2 in b]

def triple_det(p,m,k,d):
    one,_,_,_,xp,_,mat=ring(p,m)
    def t(a,b,c): return kron(kron(mat(a),mat(b)),mat(c))
    if d>=0:
        A=t(xp(d*d),xp(2*k*d),xp(k*k)); B=t(one,one,one)
    else:
        A=t(xp(d*d),one,xp(k*k)); B=t(one,xp(-2*k*d),one)
    return det([[(u-v)%p for u,v in zip(a,b)] for a,b in zip(A,B)],p)

def main():
    cases=sing=ram=0
    for p in range(17,108):
        if not prime(p): continue
        one,x,sub,mul,xp,geom,mat=ring(p,3)
        for j in (1,2,3):
            q=p**j
            hs=set(range(1,min(q,40),2)) | {p,3*p, 2*q-1-isqrt(3*q*q)}
            for h in sorted(hs):
                s=2*q-h; n=s*s
                if h<=0 or h%2==0 or not 3*q*q<=n<4*q*q or s<=0: continue
                u,w,A,B=third(h,p)
                if j%2==0 or leg(-39,p)==1:
                    expected=A*pow(2,1-u,p)*pow(11,-1,p)%p
                else:
                    expected=B*pow(2,1-w,p)*pow(3,-8*h,p)*pow(11,-1,p)%p
                actual=det(mat(geom(n)),p)
                assert actual==expected,(p,j,h,actual,expected)
                assert leg(actual,p)==leg(11*(A if j%2==0 or leg(-39,p)==1 else B),p)
                cases+=1; sing+=actual==0; ram+=s%p==0
    general=ts=tsing=0
    for p in (5,7,11,13,17,19,23):
        for j in (1,2):
            q=p**j
            for m in range(2,p):
                one,x,sub,mul,xp,geom,mat=ring(p,m)
                lo=isqrt(m*q*q-1)+1; hi=isqrt((m+1)*q*q-1)
                for s in sorted({lo|1,hi if hi%2 else hi-1,((lo+hi)//2)|1}):
                    if not lo<=s<=hi: continue
                    n=s*s; k=(s+q//2)//q; d=s-k*q
                    if d>=0:
                        assert xp(n)==mul(mul(xp(d*d),xp(2*k*d*q)),xp(k*k*q*q))
                    else:
                        assert mul(xp(n),xp(-2*k*d*q))==mul(xp(d*d),xp(k*k*q*q))
                    general+=1
                    if m<=4 and j==1:
                        # Root 1 must be excluded before inferring singularity
                        # from x^n-1. All actual singularities imply it anyway.
                        if det(mat(geom(n)),p)==0:
                            assert triple_det(p,m,k,d)==0
                            tsing+=1
                        ts+=1
    for h in range(1,32,2):
        u,w,A,B=third(h,8)  # computation modulo 8 (no field operations)
        assert A%8==(3 if h in (1,3) else 7)
        assert B%8==7
    s=41; n=s*s
    q=1<<(n.bit_length()-1)
    assert 6*q<=4*n<7*q
    assert [v for v in range(1,s+1) if 3*v*v<=n<4*v*v]==[21,22,23]
    assert not prime(21) and not prime(22) and prime(23)
    # 21,22 have two distinct prime factors, hence neither is a prime power.
    assert 21==3*7 and 22==2*11
    u,w,A,B=third(5,23)
    assert leg(11*(A if leg(-39,23)==1 else B),23)==1
    assert prime(563) and 2*563<=n<3*563
    assert leg(3*(pow(2,n,563)+1),563)==-1
    print(f"third-band exact norm checks={cases}, singular={sing}, ramified={ram}; "
          f"arbitrary-band exponent checks={general}; triple scope={ts}, singular implications={tsing}; mod-8 checks=32")
if __name__=="__main__":
    main()
