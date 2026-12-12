#!/usr/bin/env python3
"""Exact complete collision-support gates in the prime-square parent algebra."""
from functools import cache
from math import isqrt,lcm
from struct import unpack
from flint import fmpz_mat, fmpz_poly
from pathlib import Path

def phi(q):
    return fmpz_poly([1]*q), fmpz_poly([int(i%q==0) for i in range(q*(q-1)+1)])

@cache
def A(q):
    n=q*q;L=lcm(*range(1,n+1))
    return fmpz_poly([L]+[L//j for j in range(1,n+1)])

def relative(q,c):
    F,G=phi(q);Aq=(A(q)+c)%G;n=q*q
    def translate(V,r):
        v=[0]*n
        for j,s in enumerate(V.coeffs()):v[j*r%n]=s
        return fmpz_poly(v)%G
    U,D=fmpz_poly([1]),fmpz_poly()
    a=1
    for _ in range(q):
        f=translate(Aq,a)
        U,D=(U*f)%G,(D*f+U)%G
        a=a*(q+1)%n
    out=[]
    for P in (U,D):
        assert all(c==0 for i,c in enumerate(P.coeffs()) if i%q)
        out.append(fmpz_poly(P.coeffs()[::q]))
    return out

def get(f):
    r=f.read(4)
    if len(r)!=4:raise ValueError("truncated checkpoint")
    k,=unpack('<I',r)
    b=f.read(k)
    if len(b)!=k:raise ValueError("truncated checkpoint")
    return int.from_bytes(b,'little',signed=True)

def read_parent(relative_path,q):
    with relative_path.open('rb') as f:
        assert get(f)==q
        R=[fmpz_poly([get(f) for _ in range(get(f))]) for _ in (1,2)]
        assert not f.read(1)
    return R

def rows(F,C):
    X=fmpz_poly([0,1]); m=F.degree()
    C=C%F
    for _ in range(m):
        yield [C[i] for i in range(m)]
        C=(C*X)%F

def gates(q,c=0,checkpoint=None,vertical_only=False,horizontal_only=False,upper_only=False):
    F,_=phi(q)
    U,V=relative(q,c) if checkpoint is None else read_parent(checkpoint,q)
    L=(A(q)+c)%F
    C,D=(U,V) if upper_only else ((L*U)%F,(U+L*V)%F)
    rows_c=list(rows(F,C))
    m=q-1
    if vertical_only:
        H=None
    else:
        S=fmpz_mat(rows_c).snf()
        H=int(abs(S[m-2,m-2]))
        assert H
        print('horizontal Smith bits',H.bit_length(),flush=True)
    if horizontal_only:return H,None
    T=fmpz_mat(rows_c+list(rows(F,D))).hnf()
    assert all(T[i,j]==0 for i in range(m,2*m) for j in range(m))
    v=1
    for i in range(m):
        v*=int(T[i,i])
    print('vertical ideal-index bits',abs(v).bit_length(),flush=True)
    return H,abs(v)

def direct(q,c):
    n=q*q;G=fmpz_poly([1]*n)
    R=fmpz_mat(list(rows(G,-A(q)-c))).charpoly()
    return R[0].gcd(R[1])

def strip(M,p):
    e=0
    while M%p==0:M//=p;e+=1
    return M,e

def controls():
    for q in (3,5,7,11):
        h,v=gates(q)
        z=direct(q,0)
        for p in (q,31):
            if p==q:
                assert z%p and h%p and v%p
            else:
                assert (z%p==0)==(h*v%p==0)
        if q==5:
            assert z==31 and h%31==0 and v%31
        else:
            assert z==1 and h==v==1
    rows0=[(151,22656,True),(151,22737,False),(151,22688,True),
           (251,62980,False),(251,62899,False)]
    for p,c,horiz in rows0:
        h,v=gates(5,c)
        assert (h%p==0)==horiz and (v%p==0)==(not horiz)
        assert direct(5,c)%p==0
        print('actual derivative-preserving local row',p,c,'horizontal',horiz,
              'vertical',not horiz)
    print("four full actual pencils and five horizontal/vertical controls")

if __name__=="__main__":
    import sys
    if len(sys.argv)==1:
        controls()
    else:
        q=int(sys.argv[1]);path=Path(sys.argv[2])
        h,v=gates(q,checkpoint=path,vertical_only='--vertical-only' in sys.argv,
                  horizontal_only='--horizontal-only' in sys.argv,upper_only='--upper-only' in sys.argv)
        print(q,'exact gates',h,v,flush=True)
