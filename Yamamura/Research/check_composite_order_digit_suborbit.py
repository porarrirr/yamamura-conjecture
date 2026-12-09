from itertools import combinations, product
from math import prod
from sympy import factorint, n_order, primerange
from sympy.polys.galoistools import gf_gcd, gf_pow_mod, gf_sub, gf_quo
from sympy.polys.domains import ZZ

def digits(h,p):
    orders = {ell:int(n_order(p,ell)) for ell in factorint(h)}
    if 1 in orders.values(): return None
    d=int(n_order(p,h))
    slots=set()
    for b in orders.values():
        r=min(factorint(b)); t=factorint(b)[r]
        slots.add((int(r),int(t)))
    steps=[(r,d//r**(factorint(d)[r]-t+1)) for r,t in sorted(slots)]
    S={sum(a*k for a,(_,k) in zip(v,steps))%d for v in product(*(range(r) for r,k in steps))}
    R=prod(r for r,k in steps)
    assert len(S)==R and d%R==0
    assert sum(pow(p,i,h) for i in S)%h==0
    orbit={tuple(sorted((i+j)%d for i in S)) for j in range(d)}
    assert len(orbit)>=d//R
    return d,R,len(orbit)

def exact_order_gcd(P,h,p):
    x=[1,0]
    def intersect(Q,k):
        return gf_gcd(Q,gf_sub(gf_pow_mod(x,k,Q,p,ZZ),[1],p,ZZ),p,ZZ) if len(Q)>1 else [1]
    Q=intersect(P,h)
    for ell in factorint(h):
        if len(Q)>1: Q=gf_quo(Q,intersect(Q,h//ell),p,ZZ)
    return len(Q)-1

def wedge_nullity(P,R,p):
    s=len(P)-1
    basis=list(combinations(range(s),R)); loc={v:i for i,v in enumerate(basis)}
    A=[[0]*len(basis) for _ in basis]
    c=[-v*pow(int(P[0]),-1,p)%p for v in P[:0:-1]]
    for j,I in enumerate(basis):
        A[j][j]=1
        if I[-1]!=s-1:
            k=loc[tuple(i+1 for i in I)]; A[k][j]=(A[k][j]-1)%p
        else:
            tail=tuple(i+1 for i in I[:-1])
            for k,v in enumerate(c):
                if k in tail: continue
                sign=(-1)**sum(t>k for t in tail)
                i=loc[tuple(sorted((*tail,k)))]; A[i][j]=(A[i][j]-sign*v)%p
    rank=0
    for j in range(len(A)):
        pivot=next((i for i in range(rank,len(A)) if A[i][j]),None)
        if pivot is None: continue
        A[rank],A[pivot]=A[pivot],A[rank]
        inv=pow(A[rank][j],-1,p)
        for i in range(rank+1,len(A)):
            u=A[i][j]*inv%p
            if u: A[i]=[(a-u*b)%p for a,b in zip(A[i],A[rank])]
        rank+=1
    return len(A)-rank

def main():
    count=compressed=mixed=controls=hits=rank_checks=0
    for h in range(3,351,2):
        fs=factorint(h)
        if len(fs)<2: continue
        for p in primerange(3,100):
            if h%p==0: continue
            out=digits(h,p)
            if out is None: continue
            d,R,O=out; count+=1; compressed+=R<d; mixed+=len({factorint(int(n_order(p,l))).get(2,0) for l in fs})>1
            for m in range(2,min(p,10)):
                if d>m-1: continue
                P=[pow(j,-1,p) for j in range(m,0,-1)]
                degree=exact_order_gcd(P,h,p); controls+=1
                assert degree%d==0
                if degree:
                    hits+=1
                    assert R<=m-1
                    assert wedge_nullity(P,R,p)>=degree//d*O
                    rank_checks+=1
    from sympy import Poly, cyclotomic_poly, symbols
    x=symbols('x'); synthetic=0
    for h,p in [(15,7),(15,17),(35,13),(85,173),(21,5)]:
        out=digits(h,p)
        if out is None: continue
        d,R,O=out
        import warnings
        with warnings.catch_warnings():
            warnings.simplefilter('ignore')
            f=Poly(cyclotomic_poly(h,x),x,modulus=p).factor_list()[1][0][0]
        P=[int(v)%p for v in f.all_coeffs()]
        if len(P)-1>9: continue
        assert len(P)-1==d
        assert wedge_nullity(P,R,p)>=O; synthetic+=1
        if 2*d<=9:
            Q=[0]*(2*d+1)
            for i,a in enumerate(P):
                for j,b in enumerate(P): Q[i+j]=(Q[i+j]+a*b)%p
            assert wedge_nullity(Q,R,p)>=O; synthetic+=1
    assert digits(85,173)==(16,4,8)
    assert [R for R in (1,2,4,8,16) if sum(pow(173,i,85) for i in range(0,16,16//R))%85==0]==[8,16]
    print(dict(digit_checks=count,compressed=compressed,mixed_v2=mixed,harmonic_controls=controls,harmonic_hits=hits,rank_checks=rank_checks,synthetic=synthetic))

if __name__=='__main__': main()
