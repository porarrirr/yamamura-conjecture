#!/usr/bin/env python3
"""Complete tame leading-band cross-layer cut for actual prime squares."""
from argparse import ArgumentParser
from functools import cache
from itertools import combinations
from math import comb, gcd, lcm, prod
from time import monotonic
from flint import fmpz_mat, fmpz_mod_poly_ctx, nmod_poly
from sympy import factorint, isprime, primerange

def size(b,r):
    d=b-1
    return comb(d-1,min(r,d-r)-1)

def data(b,r):
    d=b-1; L=lcm(*range(1,b+1))
    # beta=L*alpha, alpha a root of monic harmonic P_b.
    a=[b*L**(d-i)//(i+1) for i in range(d)]
    k=min(r,d-r)
    lam=1 if r==k else (-1)**d*b
    return d,k,L,lam,a

@cache
def integer_det(b,r,raw=False):
    d,k,L,lam,a=data(b,r)
    val=L**k*lam
    if raw:
        T=list(combinations(range(d),k))
        idx={I:i for i,I in enumerate(T)}
        M=fmpz_mat(len(T),len(T))
        for j,I in enumerate(T):
            M[j,j]=val
            if I[-1]!=d-1:
                M[idx[tuple(t+1 for t in I)],j]-=1
            else:
                J=tuple(t+1 for t in I[:-1])
                for t in range(d):
                    if t not in J:
                        M[idx[tuple(sorted(J+(t,)))],j]+=(-1)**sum(u>t for u in J)*a[t]
    else:
        # Left coordinates on a shift chain are lambda^min(I) times
        # their values at min(I)=0. Use only the terminal equations.
        T=[(0,)+I for I in combinations(range(1,d),k-1)]
        idx={I:i for i,I in enumerate(T)}
        M=fmpz_mat(len(T),len(T))
        # Keep the original rational alpha-companion and clear a single
        # denominator L in each surviving terminal equation.
        a=[b*L//(i+1) for i in range(d)]
        powers=[lam**i for i in range(d+1)]
        for j,I0 in enumerate(T):
            shift=d-1-I0[-1]
            I=tuple(i+shift for i in I0)
            M[j,j]=L*powers[shift+1]
            J=tuple(t+1 for t in I[:-1])
            for t in range(d):
                if t not in J:
                    S=tuple(sorted(J+(t,))); m=S[0]
                    row=idx[tuple(u-m for u in S)]
                    M[row,j]+=(-1)**sum(u>t for u in J)*a[t]*powers[m]
    z=M.det()
    assert z  # All characteristic-zero harmonic roots have modulus >1.
    return z

def modular_det_scaled(b,r,m):
    # Returns det(I-lam^{-1} Lambda^k P_b) modulo m, for monic P_b.
    # All 1..N and all coefficients' denominators are units modulo m.
    d,k,_,lam,_=data(b,r)
    N=comb(d,k)
    C=fmpz_mod_poly_ctx(m)
    rev=C([b*pow(j,-1,m)%m for j in range(b,0,-1)])
    assert int(rev[0])==1
    s0=rev.derivative().mul_low(rev.inverse_series_trunc(k*N),k*N)
    inv=[0]+[pow(j,-1,m) for j in range(1,N+1)]
    S=[0]
    for n in range(1,N+1):
        sn=[0]+[-int(s0[n*i-1]) for i in range(1,k+1)]
        e=[1]
        for j in range(1,k+1):
            e.append(sum((-1)**(i-1)*e[j-i]*sn[i] for i in range(1,j+1))*inv[j]%m)
        S.append(-e[k]*inv[n]%m)
    target=C(S)
    F=C([1]); a=1
    while a<N+1:
        a=min(2*a,N+1)
        logF=F.derivative().mul_low(F.inverse_series_trunc(a-1),a-1).integral()
        F=F.mul_low(target.truncate(a)-logF+1,a)
    return int(F(pow(lam,-1,m)))

def candidates(b,f):
    r,s=sorted((f,2*f),key=lambda j:size(b,j))
    d,k,_,_,_=data(b,s)
    N=comb(d,k)
    A=abs(int(integer_det(b,r)))
    small=[]
    for p in primerange(2,max(N,b)+1):
        if A%p==0:
            if p>b:
                small.append(p)
            while A%p==0:
                A//=p
    g=1 if A==1 else gcd(A,modular_det_scaled(b,s,A))
    if g!=1:
        # Do not mistake a composite cofactor for a certified prime.
        fac={int(p):int(e) for p,e in factorint(g,limit=500000).items()}
        assert prod(p**e for p,e in fac.items())==g
        assert all(p<2**64 and isprime(p) for p in fac), ('unresolved gcd',b,f,g,fac)
        small+=list(fac)
    return small,g

@cache
def reciprocal_smith(b):
    d=b-1
    L=lcm(*range(1,b+1))
    a=[L//j for j in range(1,b+1)]
    A=fmpz_mat(2*d,2*d)
    for i in range(d):
        for j in range(d+1):
            A[i,i+j]=a[j]
            A[d+i,i+j]=a[d-j]
    S=A.snf()
    return tuple(abs(int(S[i,i])) for i in range(2*d))

def even_candidates(b,f):
    # Both even-degree Frobenius orbits are inverse-stable, so
    # the reciprocal gcd has degree >=2f, a Smith rank condition.
    d=b-1
    m=reciprocal_smith(b)[2*d-2*f]
    assert m>0
    for p in primerange(2,b+1):
        while m%p==0:
            m//=p
    if m==1:
        return [],1
    fac={int(p):int(e) for p,e in factorint(m,limit=500000).items()}
    assert prod(p**e for p,e in fac.items())==m
    assert all(p<2**64 and isprime(p) for p in fac), ('unresolved reciprocal index',b,f,fac)
    return sorted(fac),m

def possible_cross(b,f,p,any_orbits=False):
    x=nmod_poly([0,1],p)
    P=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    roots=[F for F,_ in P.factor()[1]
           if F.degree()==f and int(F[0])==(-1)**f%p]
    if len(roots)<2:
        return []
    N=p**f-1
    fac={int(q):int(e) for q,e in factorint(N,limit=500000).items()}
    assert prod(q**e for q,e in fac.items())==N
    assert all(q<2**64 and isprime(q) for q in fac), ('unresolved order',b,f,p,N,fac)
    out=[]
    for q,e in fac.items():
        if (e<2 and not any_orbits) or q<=b or q==2 or p==q or p>q*q:
            continue
        band=q*q
        while band>=p:
            band//=p
        if band!=b:
            continue
        lo=sum(x.pow_mod(q,F)==1 for F in roots)
        hi=sum(x.pow_mod(q*q,F)==1 and x.pow_mod(q,F)!=1 for F in roots)
        if ((lo+hi>=2) if any_orbits else (lo and hi)):
            out.append((q,p,b,f,lo,hi))
    return out

def controls():
    # Independent direct exterior matrices and normalized modular
    # values; modulus is composite and prime to every denominator.
    rows=((4,2),(7,3),(8,3),(8,6),(9,3),(9,6),(10,4),(10,8),(11,6))
    m=317*331
    for b,r in rows:
        d,k,L,lam,_=data(b,r);N=comb(d,k)
        t=integer_det(b,r,True)
        compact=integer_det(b,r)
        K=size(b,r)
        assert abs(t)==abs(compact)*L**(k*N-K)
        x=modular_det_scaled(b,r,m)
        assert x==int(t)%m*pow(L**k*lam,-N,m)%m
        assert x in (int(compact)%m*pow(L,-K,m)*pow(lam,-N,m)%m,
                     -int(compact)%m*pow(L,-K,m)*pow(lam,-N,m)%m)
    print('independent dense integer and composite-modulus controls:',len(rows),flush=True)

if __name__=='__main__':
    arg=ArgumentParser()
    arg.add_argument('--min-band',type=int,default=7)
    arg.add_argument('--max-band',type=int,default=16)
    arg.add_argument('--only-degree',type=int)
    arg.add_argument('--only-even',action='store_true')
    arg.add_argument('--odd-orbit-uniqueness',action='store_true')
    o=arg.parse_args()
    controls()
    total=0; rows=0
    for b in range(o.min_band,o.max_band+1):
        for f in range(3,(b-1)//2+1):
            if ((o.only_degree and f!=o.only_degree) or (o.only_even and f%2)
                    or (o.odd_orbit_uniqueness and f%2==0)):
                continue
            if 2*f==b-1: # Covers every root: product b is not 1 mod p.
                continue
            t=monotonic()
            ps,g=even_candidates(b,f) if f%2==0 else candidates(b,f)
            rows+=1; total+=len(ps)
            out=[z for p in ps for z in possible_cross(b,f,p,o.odd_orbit_uniqueness)]
            assert not out, ('ACTUAL TWO-ORBIT EVENT',out)
            print('band',b,'degree',f,'prime candidates',ps,'residual modulus',g,
                  'seconds',round(monotonic()-t,3),flush=True)
    label=f'degree {o.only_degree}' if o.only_degree else ('even degrees' if o.only_even else 'all admissible degrees')
    result='odd orbit uniqueness:' if o.odd_orbit_uniqueness else 'complete cross-layer exclusion:'
    print(result,label,
          'bands',o.min_band,'..',o.max_band,'matrix rows',rows,'short prime checks',total,flush=True)
