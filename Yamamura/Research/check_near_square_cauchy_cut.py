"""Exact replay for the saturated-long-row theorem.

The accepted S-pairs are supplied only to reconstruct two elementary
polynomial identities; no claim depends on a Gröbner walk being complete.
Every generated rational identity is checked by multiplication.
"""
from math import comb, factorial, gcd, lcm
import platform
import resource
import time

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring


q, t, X = sp.symbols("q t X")
CORE = [(1,2),(0,1),(0,4),(1,5),(0,5),(2,7),(6,8),(2,8),(9,10),(4,11),
        (5,12),(7,13),(8,14),(10,15),(12,16),(13,17),(14,18),(15,19),
        (17,20),(18,21),(21,22)]
ALT = [(1,2),(2,4),(0,5),(3,5),(3,7),(1,8),(2,9),(4,10),(6,11),(5,12),
       (8,13),(9,14),(10,15),(11,16),(13,17),(14,18),(15,19),(16,20),
       (17,21),(18,22),(19,23)]


def moment_minors():
    # Newton identities for the first six elementary symmetric coefficients
    # of 1,...,q. Verify the polynomial power sums by finite differences.
    E=[sp.Integer(1)]
    sums=[0]+[sp.summation(X**j,(X,1,q)) for j in range(1,7)]
    for j,W in enumerate(sums[1:],1):
        assert sp.expand(W-W.subs(q,q-1)-q**j)==0 and W.subs(q,0)==0
    for k in range(1,7):
        E.append(sp.factor(sum((-1)**(j-1)*E[k-j]*sums[j]
                               for j in range(1,k+1))/k))
    K=t*(q+1)
    rows=[]
    for k in range(1,7):
        h=sum((-1)**i*E[i]*sp.prod(q-i-j for j in range(k-i))*t**(k-i)
              /factorial(k-i) for i in range(k+1))
        rows.append([sp.expand(t**k*E[k]-h),
                     sp.expand(-K*t**(k-1)*E[k-1]),
                     sp.expand((-1)**k*E[k]+K*(-1)**(k-1)*E[k-1]-t**k*E[k])])
    prefactor=-q**2*t**2*(q+1)**2*(t+1)
    Ms=[]
    for k,den in enumerate((192,5760,138240,5806080),3):
        pf=prefactor*sp.prod(q-i for i in range(1,k-1))
        determinant=sp.Matrix([rows[j] for j in (0,1,k-1)]).det()
        f=sp.Poly(sp.cancel(den*determinant/pf),q,t,domain=sp.ZZ)
        assert sp.expand(den*determinant-pf*f.as_expr())==0
        Ms.append(f.as_expr())
    return Ms


def check_identities(gens, pairs):
    rd,qq,tt=ring("q,t",QQ,order="grevlex")
    inputs=list(map(rd.from_expr,gens))
    F, reps=[],[]

    def add(poly, coeffs):
        quot,rem=poly.div(F) if F else ([],poly)
        assert rem
        lc=rem.LC
        new=[(coeffs[k]-sum(quo*row[k] for quo,row in zip(quot,reps) if quo))/lc
             for k in range(len(inputs))]
        F.append(rem/lc)
        reps.append(new)

    for j,p in enumerate(inputs):
        add(p,[rd.one if i==j else rd.zero for i in range(len(inputs))])

    for i,j in pairs:
        lm=rd.monomial_lcm(F[i].LM,F[j].LM)
        a=rd.term_new(rd.monomial_div(lm,F[i].LM),QQ(1))
        b=rd.term_new(rd.monomial_div(lm,F[j].LM),QQ(1))
        add(a*F[i]-b*F[j],[a*u-b*v for u,v in zip(reps[i],reps[j])])

    targets=[tt*(tt-1)*(tt+1)*(10*tt**2+7*tt-2),
             qq*tt-qq+120*tt**4-26*tt**3-121*tt**2+28*tt-1]
    assert targets[1]-(tt-1)*(qq-10*tt+3)==(12*tt**2-11*tt-1)*(10*tt**2+7*tt-2)
    ds=[]
    for h in targets:
        Q,r=h.div(F)
        assert not r
        C=[sum(z*row[k] for z,row in zip(Q,reps) if z) for k in range(len(inputs))]
        assert sum(c*f for c,f in zip(C,inputs))==h
        ds.append(lcm(*(int(a.denominator) for c in C for a in c.values())))
    return ds


def small_mixed_controls():
    tested=0
    for q0 in range(1,10):
        for t0 in range(q0+1,2*q0):
            b=q0*(t0+1)
            rows=[]
            for r in range(1,t0+1):
                js=list(range(r,b+1,t0))
                L=lcm(*js)
                rows.append(sp.Poly.from_list([L//i for i in js[::-1]],X))
            g=0
            for P in rows[1:]:
                g=gcd(g,abs(int(rows[0].resultant(P))))
            assert g
            for p in sp.primerange(2,b+1):
                while g%p==0:
                    g//=p
            assert g==1
            tested+=1
    assert tested==36
    print("small mixed configurations",tested)


def rank_mod(A,p):
    A=[v[:] for v in A]
    rank=0
    for j in range(len(A[0])):
        pivot=next((k for k in range(rank,len(A)) if A[k][j]),None)
        if pivot is None:
            continue
        A[rank],A[pivot]=A[pivot],A[rank]
        z=pow(A[rank][j],-1,p)
        A[rank]=[(x*z)%p for x in A[rank]]
        for k in range(rank+1,len(A)):
            z=A[k][j]
            A[k]=[(x-z*y)%p for x,y in zip(A[k],A[rank])]
        rank+=1
    return rank


def first_anchor():
    p,T,b=503,19,360
    stem=56146029386543386029565058676144325099
    n=stem*stem
    assert stem%T==0 and stem%2==1 and 6*2**250 <= 4*n < 7*2**250
    assert b*p**27<=n<(b+1)*p**27
    assert sp.isprime(p) and pow(p,9,T)==1 and pow(p,3,T)!=1
    assert pow(p,171,T*T)==1 and pow(p,9,T*T)!=1
    A=[[pow(i+j*T,-1,p) if i+j*T<=b else 0
        for j in range(T)] for i in range(1,T+1)]
    assert rank_mod(A,p)==T-1 and (comb(b,T-1)-1)%p==0
    # Explicit normalized Cauchy kernel, including the actual short row.
    weights=[((-1)**j*prod_range(j*T+1,j*T+T-1)*
              pow(factorial(j)*factorial(T-1-j),-1,p))%p for j in range(T)]
    assert weights[0]==1 and all(sum(a*w for a,w in zip(row,weights))%p==0 for row in A)
    assert any(w!=pow(weights[1],j,p) for j,w in enumerate(weights))
    print("rank-only anchor",p,T,b,rank_mod(A,p),"relative order",171//9,"K",250)


def prod_range(a,b):
    return factorial(b)//factorial(a-1)


def split_base_anchor():
    p,T,q0,b=11177,127,82,10496
    root=121059829
    n=root*root
    assert root%T==0 and root%2==1 and b==q0*(T+1)
    assert 6*2**53<=4*n<7*2**53 and b*p**3<=n<(b+1)*p**3
    assert sp.isprime(p) and sp.isprime(T) and p%T==1
    assert p%(T*T)!=1 and pow(p,T,T*T)==1
    # Direct leading-band quotient in the base field, not the symbolic cut.
    qplane=sp.Poly.from_list([1]*T,X,modulus=p)
    row=sp.Poly.from_list([pow(j,-1,p) for j in reversed(range(1,b+1,T))],
                         X,modulus=p)
    assert row.gcd(qplane).is_one
    print("split-base strict-Q3 anchor",T,p,b,n,"row-one gcd 1")


if __name__=="__main__":
    start=time.monotonic()
    print("Python",platform.python_version(),"SymPy",sp.__version__)
    Ms=moment_minors()
    d0=check_identities(Ms[:3],CORE)
    d1=check_identities(Ms,ALT)
    d=[gcd(a,b) for a,b in zip(d0,d1)]
    assert d==[323481600000,6307891200000]
    assert sp.factorint(lcm(*d))=={2:15,3:6,5:5,13:2}
    print("primitive augmented minors",len(Ms),"S-pair steps",len(CORE),len(ALT),
          "certified localization gcds",d)
    small_mixed_controls()
    first_anchor()
    split_base_anchor()
    print("elapsed",round(time.monotonic()-start,3),"RSS KiB",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
