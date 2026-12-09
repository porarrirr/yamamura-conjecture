#!/usr/bin/env python3
"""Exact Gaussian periods, actual dyadic trace, and all below-degree signs."""
from collections import Counter
from itertools import product
from math import gcd

from flint import nmod_poly
from sympy import Poly, Symbol, cyclotomic_poly, divisors, factorint, primerange, primitive_root

F=91
Q,R=7,13
X=Symbol("X")
GAMMA=(-3,-3,-2)


def local_label(q,g):
    e=(q-1)//3
    keys={pow(g,e*j,q):j for j in range(3)}
    return {a:keys[pow(a,e,q)] for a in range(1,q)}


A=local_label(Q,3)
B=local_label(R,2)


def label(a):
    return (A[a%Q]+B[a%R])%3


def det(a):
    (b,c,d),(e,f,g),(h,i,j)=a
    return b*(f*j-g*i)-c*(e*j-g*h)+d*(e*i-f*h)


def gaussian():
    C=[tuple(a for a in range(1,F) if gcd(a,F)==1 and label(a)==i) for i in range(3)]
    assert [len(c) for c in C]==[24]*3
    assert A[2] and B[2] and label(2)==0
    assert label(3)==label(5)==2 and label(F-1)==0
    T={}
    for i,j in product(range(3),repeat=2):
        coeff=Counter((a+b)%F for a,b in product(C[i],C[j]))
        vals=[]
        for cls in C:
            out=[]
            for a in cls:
                # Two CRT axes. Replace each 1 by minus the sum of the
                # nontrivial prime-conductor roots in that coordinate.
                q_zero=(a-a%Q*pow(R,-1,Q)*R)%F
                r_zero=(a-a%R*pow(Q,-1,R)*Q)%F
                out.append(coeff[a]-coeff[q_zero]-coeff[r_zero]+coeff[0])
            assert len(set(out))==1
            vals.append(out[0])
        T[i,j]=vals
    def mat(v):
        return [[sum(v[i]*T[i,j][k] for i in range(3))
                 for j in range(3)] for k in range(3)]
    def tr(v):
        m=mat(v)
        return sum(m[i][i] for i in range(3))
    assert det([[tr(T[i,j]) for j in range(3)] for i in range(3)])==F*F
    assert abs(det(mat(GAMMA)))==8
    pts=[b for b in product(range(2),repeat=3) if sum(b)%2==1 and
         all((sum(v*x for v,x in zip(u,b))-b[i]*b[j])%2==0 for (i,j),u in T.items())]
    assert sorted(pts)==[(0,0,1),(0,1,0),(1,0,0)]
    places=[next(b for b in pts if sum(GAMMA[i]*b[(i+j)%3] for i in range(3))%2==0)
            for j in range(3)]
    return C,places


def quartile(n):
    M=1<<(n.bit_length()-1)
    return 6*M<=4*n<7*M


def phi2(d):
    rad=1
    for p in factorint(d):
        rad*=int(p)
    return sum(1 << (e[0]*(d//rad)) for e,c in Poly(cyclotomic_poly(rad,X),X).terms()
               if int(c)%2)


def rem2(a,b):
    while a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a


def actual_norm_digit(n,d):
    """Coefficients of (A_d bar(A_d)-1)/4 mod 2 via the actual denominators."""
    M=1<<(n.bit_length()-1)
    assert quartile(n) and M>=16
    a=Counter()
    for j in range(M//4,n+1,M//4):
        b=j
        u=M
        while b%2==0:
            b//=2
            u//=2
        a[j%d]+=u*pow(b,-1,8)
    terms=Counter({0:-1})
    for (i,c),(j,e) in product(a.items(),repeat=2):
        terms[(i-j)%d]+=c*e
    assert all(c%4==0 for c in terms.values())
    return [i for i,c in terms.items() if c%8==4]


def direct_dyadic(n,C,places):
    acc=set()
    rational=0
    comparisons=0
    for d0 in divisors(n):
        d=int(d0)
        if d==1:
            continue
        v=actual_norm_digit(n,d)
        pol=phi2(d)
        tr=0
        for a in range(1,(d+1)//2):
            if gcd(a,d)!=1 or (d%F==0 and label(a)!=0):
                continue
            for j in v:
                tr^=1<<((a*j)%d)
        if d%F:
            b=rem2(tr,pol)
            assert b in (0,1)
            rational^=b
        else:
            m=d//F
            predicted=set()
            if gcd(m,F)==1:
                for j in (1,3):
                    # Sum over m-th unit roots. The only odd prime-power
                    # exponent where j=3 differs at 3 is 2 rather than 1.
                    fs=factorint(m)
                    if all(e==(2 if r==3 and j==3 else 1) for r,e in fs.items()):
                        predicted^={label(j*pow(m,-1,F)%F)}
            b=0
            for i in predicted:
                for e in C[i]:
                    b^=1<<(e*(d//F))
            assert rem2(tr^b,pol)==0, (n,d)
            acc^=predicted
        comparisons+=1
    assert rational==0
    assert comparisons==26
    # (1+[3])(1+[5^-1]) reduces to X+X^2.
    assert acc=={1,2}
    digit=[sum(p[i] for i in acc)%2 for p in places]
    assert digit==[1,0,1]
    return [digit[i]^digit[(i+1)%3] for i in range(3)]


def critical_depth_one(n,p,d,z,N):
    """p^e F, including the constant; z is a linear residue root."""
    p2=p*p
    Z=pow(z,p,p2)
    assert pow(Z,d,p2)==1 and pow(Z,p,p2)==Z
    v=N%p2
    y=1
    for j in range(1,n//(N//p)+1):
        y=y*Z%p2
        c=p*pow(j,-1,p2) if j%p else pow(j//p,-1,p2)
        v=(v+c*y)%p2
    assert v%p==0 and v
    return v//p


def signed_vector(p,d,z,C):
    g=int(primitive_root(p))
    w=pow(g,(p-1)//F,p)
    et=[sum(pow(w,a,p) for a in cls)%p for cls in C]
    gam=[sum(GAMMA[i]*et[(i+j)%3] for i in range(3))%p for j in range(3)]
    zf=pow(z,d//F,p)
    j=label(next(i for i in range(1,F) if pow(w,i,p)==zf))
    v=[gam[(j+k)%3]*pow(gam[(j+k+1)%3],-1,p)%p for k in range(3)]
    cs=[pow(a,(p-1)//2,p) for a in v]
    assert set(cs)<={1,p-1}
    return j,[int(c==p-1) for c in cs]


def below_degree(n,C):
    counted=[0]*5
    rows=[]
    sig=[0]*3
    rad=tuple(int(r) for r in factorint(n))
    assert rad==(5,7,13) and label(5)!=0
    for pp in primerange(3,n//2+1):
        p=int(pp)
        if gcd(n,p)!=1 or label(p)!=0:
            continue
        N=p
        while N*p<=n:
            N*=p
        m=n//N
        if m<=1:
            continue
        if any(pow(p,(q-1)//2,q)!=1 for q in (Q,R)):
            continue
        counted[0]+=1
        inv=[0,1]+[0]*(m-1)
        for j in range(2,m+1):
            inv[j]=p-(p//j)*inv[p%j]%p
        x=nmod_poly([0,1],p)
        H=nmod_poly(inv[1:],p)
        g=(x.pow_mod(n,H)-1).gcd(H)
        if not g.degree():
            continue
        counted[1]+=1
        for h,_ in g.factor()[1]:
            counted[2]+=1
            if h.degree()%2==0:
                continue
            counted[3]+=1
            d=n
            for q in rad:
                while d%q==0 and x.pow_mod(d//q,h).is_one():
                    d//=q
            if d%F:
                continue
            counted[4]+=1
            assert h.degree()==1
            z=-int(h[0])%p
            u=critical_depth_one(n,p,d,z,N)
            j,bits=signed_vector(p,d,z,C)
            rows.append((p,d,z,j,u,bits))
            sig=[a^b for a,b in zip(sig,bits)]
    assert counted==[825,5,5,5,4]
    assert rows==[
        (3823,637,278,2,423,[1,0,1]),
        (4733,1183,1296,2,1884,[0,0,0]),
        (15289,91,6728,0,7385,[1,0,1]),
        (82811,41405,82809,0,34232,[1,0,1]),
    ]
    assert sig==[1,0,1]
    return sig


if __name__=="__main__":
    C,places=gaussian()
    n=455**2
    total=direct_dyadic(n,C,places)
    below=below_degree(n,C)
    res=[a^b for a,b in zip(total,below)]
    assert total==[1,1,0] and res==[0,1,1]
    admissible=[x for x in range(1,F) if gcd(x,F)==1 and label(x)==0 and
                pow(x,3,Q)==1 and pow(x,3,R)==1]
    print("PASS: actual dyadic contrasts",total,"below",below,"above",res,
          "allowed mod-91 classes",admissible)
