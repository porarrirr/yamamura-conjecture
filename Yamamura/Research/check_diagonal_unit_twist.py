#!/usr/bin/env python3
"""Second-lane replay for the exact #471 control. --below requires python-flint."""
from itertools import product
from math import gcd, isqrt
import sys

N, P, F = 50936769, 67915693, 793
K = N // 3
ROOTS = (41678604, 30971853)
GAMMA = (-9, -7, -8)
LOW = (
    (65027, 793, 18429), (128467, 64233, 363), (556687, 92781, 373692),
    (7836427, 435357, 6884435), (10448569, 1306071, 7386737),
    (12532573, 7137, 10785675), (16700581, 835029, 3627557),
)
LOW_B = ((1,1,0), (1,0,1), (1,1,0), (1,1,0), (1,0,1), (0,0,0), (0,0,0))


def cub(a, q):
    return next(j for j in range(3) if pow(a, (q-1)//3, q) ==
                pow(2, j*(q-1)//3, q))


L = {a:(cub(a%13,13)+2*cub(a%61,61))%3 for a in range(1,F) if gcd(a,F)==1}
CS = [[a for a in L if L[a]==j] for j in range(3)]


def det(a):
    (a,b,c),(d,e,f),(g,h,i)=a
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def field():
    assert L[2] == 0 and L[3] == 1
    T = {}
    for i,j in product(range(3),repeat=2):
        def coef(k):
            return sum(L.get((k-a)%F) == j for a in CS[i])
        const = coef(0)
        T[i,j] = [coef(a)-coef((a-a%13*pow(61,-1,13)*61)%F) -
                  coef((a-a%61*pow(13,-1,61)*13)%F)+const for a in
                  (S[0] for S in CS)]
    def mat(v):
        return [[sum(v[i]*T[i,j][k] for i in range(3))
                 for j in range(3)] for k in range(3)]
    def tr(v):
        m=mat(v)
        return sum(m[i][i] for i in range(3))
    assert det([[tr(T[i,j]) for j in range(3)] for i in range(3)]) == F*F
    assert abs(det(mat(GAMMA)))==512
    pts=[t for t in product((0,1),repeat=3) if sum(t)%2==1 and
         all(sum(a*b for a,b in zip(v,t))%2==t[i]*t[j]
             for (i,j),v in T.items())]
    assert len(pts)==3
    row=[next(t for t in pts if sum(GAMMA[i]*t[(i+j)%3] for i in range(3))%2==0)
         for j in range(3)]
    d=[(t[0]+t[1])%2 for t in row]
    assert d==[0,1,1]
    return tuple(d[i]^d[(i+1)%3] for i in range(3))


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p)+1))


def theta(p):
    assert (p-1)%F==0
    for a in range(2,p):
        w=pow(a,(p-1)//F,p)
        if pow(w,13,p)!=1 and pow(w,61,p)!=1:
            return w
    raise ValueError(p)


def add(a, b):
    return tuple(x^y for x,y in zip(a,b))


def bits(p, roots, w=None):
    if w is None:
        w=theta(p)
    W=[pow(w,i,p) for i in range(F)]
    et=[sum(W[a] for a in c)%p for c in CS]
    gamma=[sum(GAMMA[i]*et[(i+j)%3] for i in range(3))%p for j in range(3)]
    U=[]
    for c in CS:
        u=1
        for a in c:
            if a <= F//2:
                u=u*W[-a%F]*(1-W[3*a%F])*pow((1-W[a])%p,-1,p)%p
        U.append(u)
    l=tuple(L[W.index(pow(x,d//F,p))] for d,x in roots)
    def sign(z):
        b=pow(z,(p-1)//2,p)
        assert b in (1,p-1)
        return int(b==p-1)
    def col(V):
        chi=[sign(V[j]) for j in range(3)]
        return tuple(sum(chi[(j+s)%3]^chi[(j+s+1)%3] for s in l)%2 for j in range(3))
    return l,U,col(gamma),col(U)


def audit_below():
    """Exact candidate positions, independently of the stored lift digits."""
    from flint import nmod_poly as Poly
    b=bytearray(b'\1')*(N//2+1);b[:2]=b'\0\0'
    for j in range(2,isqrt(N//2)+1):
        if b[j]:
            b[j*j::j]=b'\0'*((N//2-j*j)//j+1)
    eligible=0
    rows=[]
    for p,ok in enumerate(b):
        if not ok or p==2 or gcd(p,N)!=1 or L[p%F]!=0:
            continue
        if pow(p,6,13)!=1 or pow(p,30,61)!=1:
            continue # any relative orbit with 793 in the conductor is even-degree
        h=p
        while h*p<=N:
            h*=p
        m=N//h
        if m<=1:
            continue
        eligible+=1
        inv=[0,1]+[0]*(m-1)
        for j in range(2,m+1):
            inv[j]=p-p//j*inv[p%j]%p
        H=Poly(inv[1:],p);X=Poly([0,1],p)
        T=H.gcd(X.pow_mod(N,H)-1)
        if T.degree()<1:
            continue
        for t,_ in T.factor()[1]:
            if t.degree()%2==0:continue
            d=N
            for q in (3,13,61):
                while d%q==0 and X.pow_mod(d//q,t).is_one():
                    d//=q
            if d%F==0:
                assert t.degree()==1 and h==p
                rows.append((p,d,int(t[0])))
    assert eligible==132667 and tuple(rows)==LOW, (eligible, rows)
    print("132667 lower-prime candidate rows PASS")


def main():
    assert prime(P) and P==4*K+1 and 6*2**25<4*N<7*2**25
    assert [pow(x,K,P) for x in ROOTS]==[1,1]
    assert all(pow(x,K//q,P)!=1 for x,q in product(ROOTS,(3,13,61)))
    assert (54164646*54541366*43337472*23607830)%P==33669152**2%P==62895789
    contrast=field()
    l,U,A,B=bits(P,[(K,x) for x in ROOTS],pow(5,(P-1)//F,P))
    assert l==(0,1) and U==[6792709,45954473,27044577]
    assert contrast==A==(1,0,1) and B==(1,1,0)
    assert add(A,B)==(0,1,1)
    RB=R0=(0,0,0)
    for row,expected in zip(LOW,LOW_B):
        p,d,c=row
        assert prime(p) and p*p>N and pow(p-c,d,p)==1
        _,_,a,b=bits(p,[(d,p-c)])
        assert b==expected
        R0,RB=add(R0,a),add(RB,b)
    assert RB==R0==(1,1,0)
    assert add(add(contrast,R0),A)==(1,1,0) and add(RB,B)==(0,0,0)
    # Rotates of the same unit span the entire sign plane at this column.
    assert {B, (B[2],B[0],B[1]), (B[1],B[2],B[0]), (0,0,0)} == \
           {(0,0,0),(1,1,0),(0,1,1),(1,0,1)}
    print("Unit-plane residues, off-diagonal angular square, and two-lane residual PASS")
    if "--below" in sys.argv:
        audit_below()


if __name__=="__main__":
    main()
