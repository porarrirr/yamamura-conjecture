#!/usr/bin/env python3
"""Actual prime-square dyadic and relative-content arithmetic."""
from math import gcd,lcm,isqrt
import sys

from flint import fmpz_poly,nmod_poly,ctx
from sympy import primerange

def q3(n):
    M=1<<(n.bit_length()-1)
    return 6*M<=4*n<7*M


def phi2(d,q):
    t=d//q
    return sum(1<<(t*i) for i in range(q))


def rem2(a,b):
    while a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a


def digit_poly(n,d):
    M=1<<(n.bit_length()-1)
    assert q3(n) and M>=16
    a={}
    for j in range(M//4,n+1,M//4):
        u=M;t=j
        while t%2==0:
            t//=2;u//=2
        a[j%d]=a.get(j%d,0)+u*pow(t,-1,8)
    b={0:-1}
    for i,v in a.items():
        for j,w in a.items():
            e=(i-j)%d
            b[e]=b.get(e,0)+v*w
    assert all(v%4==0 for v in b.values())
    return [i for i,v in b.items() if v%8==4]


def dyadic(q):
    n=q*q
    assert q%24==17 and q3(n)
    acc=0
    for d in [q,n]:
        exponents=digit_poly(n,d)
        a=0
        for u in range(1,(d+1)//2):
            if gcd(u,d)==1 and pow(u,(q-1)//2,q)==1:
                for v in exponents:a^=1<<((u*v)%d)
        digit=rem2(a,phi2(d,q))
        assert digit==(1 if d==q else 0)
        acc^=digit
    assert acc==1


def below(q,a,b):
    n=q*q
    odd=(q-1)//((q-1)&-(q-1))
    rows=[]
    comparisons=0
    for pp in primerange(3,n//2+1):
        p=int(pp)
        if p==q or pow(p,odd,q)!=1:
            continue
        M=p
        while M*p<=n:M*=p
        m=n//M
        if m<=1:continue
        comparisons+=1
        x=nmod_poly([0,1],p)
        H=nmod_poly([pow(j,-1,p) for j in range(1,m+1)],p)
        D=H.gcd(x.pow_mod(n,H)-1)
        if not D.degree():continue
        for G,_ in D.factor()[1]:
            if G.degree()%2==0:continue
            d=q if x.pow_mod(q,G).is_one() else n
            z=x.pow_mod(d//q,G)
            von=nmod_poly([1],p)
            sq=nmod_poly([],p)
            for j in range(1,q):
                von=von*z%G
                sq=(sq+(1 if pow(j,(q-1)//2,q)==1 else -1)*von)%G
            assert (sq*sq-q)%G==0
            g=(a+b*sq)*pow(2,-1,p)%G
            assert g.degree()==0
            chi=pow(int(g[0]),(p-1)//2,p)
            assert G.degree()==1
            y=-int(G[0])%p
            Z=pow(y,p,p*p)
            V=M%(p*p);u=1
            for j in range(1,n//(M//p)+1):
                u=u*Z%(p*p)
                V=(V+u*(p*pow(j,-1,p*p) if j%p else pow(j//p,-1,p*p)))%(p*p)
            assert V and V%p==0
            rows.append((p,d,y,V//p,chi))
    return comparisons,rows


def reduce_cyclotomic(z,d,q):
    a=z.coeffs()
    t=d//q
    assert len(a)<=2*d-1
    a.extend([0]*(2*d-len(a)))
    for i in range(d):
        a[i]+=a[i+d]
    for j in range(t):
        c=a[d-t+j]
        if c:
            for i in range(q-1):
                a[i*t+j]-=c
    return fmpz_poly(a[:d-t])


def relative_coeffs(q,n,d,L,g):
    # For a primitive root g mod d, g^2 generates Gal(K_d/E).
    assert all(pow(g,(d-d//q)//r,d)!=1 for r in (2,5) if (d-d//q)%r==0)
    if d!=q:
        assert pow(g,(d-d//q)//q,d)!=1
    h=g*g%d
    a=[0]*d
    for j in range(1,n+1):
        a[j%d]+=L//j
    a[0]+=L
    A=reduce_cyclotomic(fmpz_poly(a),d,q)
    def sigma(B,z):
        a=[0]*d
        for j,c in enumerate(B.coeffs()):
            a[j*z%d]=c
        return reduce_cyclotomic(fmpz_poly(a),d,q)
    def norm(k):
        if k==1:return A
        j=k//2
        B=norm(j)
        C=reduce_cyclotomic(B*sigma(B,pow(h,j,d)),d,q)
        if k%2:
            C=reduce_cyclotomic(C*sigma(A,pow(h,2*j,d)),d,q)
        return C
    N=norm((d-d//q)//2)
    t=d//q
    u=next(j for j in range(1,q-1) if pow(j,(q-1)//2,q)==q-1)
    # omega=(1+sqrt(q))/2 has coefficient -1 at nonsquare exponents
    # and zero at all others after the cyclotomic reduction.
    a,b=int(N[0]),-int(N[u*t])
    for j in range(d-t):
        assert N[j]==(a if j==0 else (-b if j%t==0 and pow(j//t,(q-1)//2,q)==q-1 else 0))
    return a,b


def exact_content():
    ctx.threads=4
    q=41;n=q*q;g=6;L=lcm(*range(1,n+1))
    assert pow(g,(q-1)//2,q)!=1 and pow(g,(q-1)//5,q)!=1
    a,b=relative_coeffs(q,n,q,L,g)
    c,d=relative_coeffs(q,n,n,L,g)
    u,v=a*c+((q-1)//4)*b*d, a*d+b*c+b*d
    content=gcd(u,v)
    pn=u*u+u*v-((q-1)//4)*v*v
    assert pn>0 and content==1
    assert (u.bit_length(),v.bit_length(),pn.bit_length())==(2048003,2048002,4095998)
    assert isqrt(pn)**2!=pn
    print("actual content bits / mod 8:",content.bit_length(),content%8,flush=True)
    print("coefficient bits:",u.bit_length(),v.bit_length(),"absolute norm bits:",pn.bit_length(),flush=True)
    print("norm square:",isqrt(pn)**2==pn,flush=True)


if __name__=="__main__":
    for q,a,b,want in [(41,7,1,(12,[(83,41,70,15,1)])),
                       (113,11,1,(51,[(227,113,136,105,1)]))]:
        assert a*a-q*b*b==8
        dyadic(q)
        assert below(q,a,b)==want
    print("dyadic digits and all eligible below-degree marked columns PASS",flush=True)
    if "--content" in sys.argv:
        exact_content()
