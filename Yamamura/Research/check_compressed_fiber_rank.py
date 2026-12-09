"""Exact compressed-band full-fiber checks. Python 3, SymPy 1.14.0."""
from math import prod
import sympy as S
from sympy.polys.galoistools import gf_pow_mod, gf_gcd
from sympy.polys.domains import ZZ
X=S.Symbol('X')

def poly(cs,p):
    return S.Poly.from_list(list(reversed(cs)),X,modulus=p)

def blocks(m,L,p):
    return [poly([pow(k,-1,p) for k in range(r,m+1,L)],p)
            for r in range(1,L+1)]

def check(m,L,p):
    M,s=divmod(m,L)
    B=blocks(m,L,p)
    g=B[0]
    for b in B[1:]: g=S.gcd(g,b)
    # Check each Euler construction against independent coefficients and
    # derivative gcds; no assumption on y other than y != 0 is needed.
    gg=[]
    for rs,K in [(range(1,s+1),M+1),(range(s+1,L+1),M)]:
        rs=list(rs)
        if not rs: continue
        C=[pow(prod(L*h+r for r in rs)%p,-1,p) for h in range(K)]
        P=poly(C,p)
        for r in rs:
            got=poly([c*prod(L*h+t for t in rs if t!=r)%p
                      for h,c in enumerate(C)],p)
            assert got==B[r-1]
        d=P; h=P
        for _ in range(1,len(rs)):
            d=d.diff(); h=S.gcd(h,d)
        # gcd of derivatives is generally not squarefree; compare radicals.
        gg.append(h.sqf_part())
    h=gg[0]
    for t in gg[1:]: h=S.gcd(h,t)
    assert g.sqf_part()==h.monic()
    D=g.sqf_part().degree()
    if D:
        assert D*(L-s)<=M-1
        if s: assert D*s<=M
        assert D<=M+int(s>0)-min(L,M)
    H=poly([0]+[pow(k,-1,p) for k in range(1,m+1)],p)
    # independent full-fiber divisibility (X^L substitution)
    assert H.rem(poly([int(g.nth(i//L)) if i%L==0 else 0
                       for i in range(L*g.degree()+1)],p)).is_zero
    return D

def primitive_gcd(q,a,p):
    n=q**a; pe=p
    while pe*p<=n: pe*=p
    m=n//pe
    H=[pow(k,-1,p) for k in range(m,0,-1)]
    def d(e):
        r=gf_pow_mod([1,0],e,H,p,ZZ)
        if r: r[-1]=(r[-1]-1)%p
        else: r=[p-1]
        return len(gf_gcd(H,r,p,ZZ))-1
    return d(n)-d(n//q)

def main():
    count=hits=0
    for p in [3,5,7,11,13,17,19,23,29,31]:
        for m in range(2,p):
            for L in range(2,m+1):
                D=check(m,L,p);count+=1;hits+=bool(D)
    print('block/operator/derivative checks',count,'nonempty',hits)
    for q,a,p in [(31,4,6287),(17,6,15541),(31,5,6287)]:
        n=q**a; b=int(S.n_order(p,q));t=0;v=p**b-1
        while v%q==0:t+=1;v//=q
        L=q**(a-t);pe=p
        while pe*p<=n:pe*=p
        m=n//pe; M,s=divmod(m,L)
        assert b*L<=m and t>=a//2+1
        assert b*(L-s)>M-1 or (s and b*s>M)
        if q==17:
            assert L-s<=M-b and s<=M+1-b and L<=M+1-b
        B=blocks(m,L,p);g=B[0]
        for f in B[1:]:g=S.gcd(g,f)
        assert g.degree()==0
        if q==31 and a==4: assert primitive_gcd(q,a,p)==0
        if a==5:
            phi=int(S.totient(b))
            assert (2*phi-1)*t<=phi*a
            assert pow(p,b,q**t)==1 and int(S.n_order(p,q))==b
        print('strict example',n,p,b,t,L,m,M,s,'block gcd degree',g.degree())
    print('SymPy',S.__version__)
if __name__=='__main__':main()
