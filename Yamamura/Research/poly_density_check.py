from math import isqrt
from sympy import primerange, factorint, n_order, Poly, symbols

POLYS = [(1,1), (0,0,1), (1,-2,3), (1,0,0,1), (5,-1,0,0,1)]
def value(a,t):
    v=0
    for c in reversed(a): v=v*t+c
    return v

def chi(x,p):
    v=pow(x%p,(p-1)//2,p)
    return -1 if v==p-1 else v

def replay():
    cases=0; correlations=0; decompositions=0; fibers=0
    for p0 in primerange(1000,100000):
        p=int(p0); r=int(n_order(2,p)); fac=factorint(r); Q=int(max(fac))
        if Q**20 <= p**11 or fac[Q]!=1: continue
        ell=next((int(l) for l in fac if l>=11 and l!=Q and fac[l]==1),None)
        if ell is None: continue
        b=r//(ell*Q)
        g=pow(2,(r//ell)*pow(r//ell,-1,ell),p)
        h=pow(2,(r//Q)*pow(r//Q,-1,Q),p)
        j=1 if b==1 else pow(2,(r//b)*pow(r//b,-1,b),p)
        H=[pow(h,i,p) for i in range(Q)]
        root=isqrt(p)+1
        for a in POLYS:
            d=len(a)-1
            vs=[value(a,t)%ell for t in range(ell)]
            assert max(vs.count(v) for v in set(vs))<=d
            for t in range(20):
                z=value(a,t)
                assert pow(2,z%r,p)==pow(g,z%ell,p)*pow(h,z%Q,p)*pow(j,z%b,p)%p
                decompositions+=1
            for u in (1,2,3):
                C=[u*x%p for x in H]; gs=[pow(g,v,p) for v in vs]
                rows=[[chi(c*k+1,p) for c in C] for k in set(gs)]
                for i in range(min(4,len(rows))):
                    for k in range(i):
                        assert abs(sum(x*y for x,y in zip(rows[i],rows[k])))<=2*root+1
                        correlations+=1
                sums=[sum(chi(c*k+1,p) for k in gs) for c in C]
                assert sum(s*s for s in sums)*ell <= d*ell*ell*Q + (2*root+1)*ell**3
                idx=[value(a,t)%Q for t in range(Q)]
                counts={}
                for i in idx: counts[i]=counts.get(i,0)+1
                assert max(counts.values())<=d; fibers+=1
                for i in range(Q):
                    s=sums[i]; zeros=sum((C[i]*k+1)%p==0 for k in gs)
                    if 4*abs(s)<=ell and 4*d<=ell:
                        assert zeros<=d and 2*(ell+abs(s)+zeros)<=3*ell
                cases+=1
        if cases>=90: break
    x=symbols('x'); direct=0
    for p0 in primerange(5,37):
        p=int(p0)
        for n in range(2*p,3*p):
            if n%4!=1 or n%p==0: continue
            G=Poly(sum(x**i for i in range(n)),x,modulus=p)
            A=Poly(x**p+pow(2,-1,p)*x**(2*p),x,modulus=p)
            expected=(pow(2,n,p)+1)*pow(3*pow(2,n-1,p),-1,p)%p
            assert int(G.resultant(A))%p==expected
            direct+=1
    print(f'coset moment cases={cases}; pair correlations={correlations}; CRT identities={decompositions}; fiber bounds={fibers}; direct modular resultants={direct}')
if __name__=='__main__': replay()
