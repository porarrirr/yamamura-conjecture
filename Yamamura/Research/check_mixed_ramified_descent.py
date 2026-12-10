#!/usr/bin/env python3
"""Exact modular quotient, determinant, and singular-tower controls."""
from math import isqrt, lcm, prod
from random import Random
import argparse

from flint import fmpz_poly, nmod_poly


def e_log(m, p):
    e = 0
    while m >= p:
        m //= p
        e += 1
    return e


def normalized(m, p, j, precision, constant):
    """p^(e+j) times the true H or F polynomial modulo p^precision."""
    e = e_log(m, p) + j
    mod, n = p**precision, m*p**j
    c = [0]*(n+1)
    if constant:
        c[0] = p**e % mod
    for v in range(max(0, e-precision+1), e+1):
        Q, scale = p**v, p**(e-v)
        for i in range(1, n//Q+1):
            if i%p:
                c[Q*i] = scale*pow(i,-1,mod)%mod
    return c


def sparse_step(a, d):
    out = [0]*((len(a)-1)*d+1)
    out[::d] = a
    return out


def mixed_poly(m, p, j, modulus):
    return nmod_poly(sparse_step([1]*m,p**j),modulus)


def check_precision(m, p, j, r):
    assert m>1 and m%p and 0<=r<j
    e = e_log(m,p)
    P = e+2*r+2
    k = e+r+1
    assert P>k
    # Include the actual terminal constant even if J is not yet large enough
    # to discard it at this precision.
    mod = p**(P+1)
    d = p**(j-r)
    a = normalized(m,p,j,P+1,True)
    b = normalized(m,p,r,P+1,False)
    b[0] = a[0]
    C = nmod_poly(sparse_step(b,d),mod)
    A = nmod_poly(a,mod)
    diff = (A-C)%mixed_poly(m,p,j,mod)
    assert all(int(x)%p**P==0 for x in diff.coeffs())
    # Independent next-digit formula: only the FIRST omitted layer
    # survives. Validate the signed finite-dilogarithm correction exactly.
    dl = nmod_poly(sparse_step([0]+[pow(u,-2,p) for u in range(1,p)],
                                p**(j-r-1)),mod)
    gs = nmod_poly(sparse_step([1]*(p**r),p**(j-r)),mod)
    wt = nmod_poly(sparse_step(list(range(m)),p**j),mod)
    correction = (-p**P * dl * gs * wt) % mixed_poly(m,p,j,mod)
    assert correction == diff
    # The raw polynomial knows only e+r+1 and usually is not congruent at P.
    before = A-C
    assert all(int(x)%p**k==0 for x in before.coeffs())
    assert any(int(x)%p**(k+1) for x in before.coeffs())
    # Independently check the weaker pure-block precision.
    pureP = e+r+1+(r+1)//2
    # Evaluate separately in each maximal cyclotomic-order factor. Combining
    # them integrally first would impose a false lattice statement.
    for h in range(1,j+1):
        Qpure = nmod_poly(sparse_step([1]*p,p**(h-1)),mod)
        assert all(int(x)%p**pureP==0 for x in (before%Qpure).coeffs())
    return bool(diff)


def blocks(m,p,j,r,trials):
    P=e_log(m,p)+2*r+2
    mod,d=p**P,p**(j-r)
    qlo=mixed_poly(m,p,r,mod)
    qhi=mixed_poly(m,p,j,mod)
    A=nmod_poly(normalized(m,p,j,P,True),mod)
    row=normalized(m,p,r,P,False)
    row[0]=p**(e_log(m,p)+j)%mod
    B=nmod_poly(row,mod)
    random=Random((m,p,j,r).__hash__())
    for _ in range(trials):
        src=[random.randrange(mod) for _ in range(qhi.degree())]
        lhs=(A*nmod_poly(src,mod))%qhi
        C=[0]*qhi.degree()
        for b in range(d):
            dst=(B*nmod_poly(src[b::d],mod))%qlo
            for k,v in enumerate(dst.coeffs()):
                C[b+d*k]=int(v)
        assert lhs==nmod_poly(C,mod)
    return trials


def smith_bounded(matrix,p,P):
    """Unit-pivot diagonalization in the DVR, represented modulo p^P."""
    modulus=p**P
    A=[[int(x)%modulus for x in row] for row in matrix]
    n=len(A)
    pw=[p**i for i in range(P+1)]
    def val(x):
        if not x:
            return P
        v=0
        while x%p==0:
            x//=p
            v+=1
        return v
    out=[]
    for k in range(n):
        v,i,j=min((val(A[i][j]),i,j) for i in range(k,n) for j in range(k,n))
        if v==P:
            return out+[P]*(n-k)
        A[k],A[i]=A[i],A[k]
        for row in A:
            row[k],row[j]=row[j],row[k]
        out.append(v)
        scalar=pow(A[k][k]//pw[v],-1,modulus)
        for i in range(k+1,n):
            h=(A[i][k]//pw[v])*scalar%modulus
            for j in range(k+1,n):
                A[i][j]=(A[i][j]-h*A[k][j])%modulus
            A[i][k]=0
    return out


def matrix(f,g,p,P):
    mod=p**P
    A=nmod_poly(f,mod)
    x=nmod_poly([0,1],mod)
    columns=[]
    for _ in range(g.degree()):
        A=A%g
        columns.append([int(A[k]) for k in range(g.degree())])
        A*=x
    return list(zip(*columns))


def full_smith(m,p,j,r):
    P=e_log(m,p)+2*r+2
    mod,d=p**P,p**(j-r)
    qlo=mixed_poly(m,p,r,mod)
    qhi=mixed_poly(m,p,j,mod)
    a=normalized(m,p,j,P,True)
    b=normalized(m,p,r,P,False)
    b[0]=a[0]
    low=smith_bounded(matrix(b,qlo,p,P),p,P)
    high=smith_bounded(matrix(a,qhi,p,P),p,P)
    assert high==sorted(low*d)
    return low,high


def deep_smith_control():
    """Actual seed m=9,p=37,r=1: determinant is 0 mod p^4 but pivots are not."""
    m,p,r,P=9,37,1,4
    q=mixed_poly(m,p,r,p**P)
    row=normalized(m,p,r,P,False)
    sm=smith_bounded(matrix(row,q,p,P),p,P)
    assert sm==[0]*259+[1]*37
    assert sum(sm)==37>=P>max(sm)
    # Direct equality on independent full-height vectors, even though a
    # determinant computed only at this precision would give residue zero.
    assert blocks(m,p,2,r,6)==6
    print("m=9,p=37,r=1: actual mixed pivots 259 units + 37 of depth 1, v(det)=37")


def pure_order_counterexample():
    """Pointwise pure precision need not hold in the unsplit integral packet."""
    m,p,j,r=81,5,4,1
    P=e_log(m,p)+2*r+2
    mod=p**(P+1)
    A=nmod_poly(normalized(m,p,j,P+1,True),mod)
    b=normalized(m,p,r,P+1,False)
    b[0]=int(A[0])
    diff=A-nmod_poly(sparse_step(b,p**(j-r)),mod)
    n=m*p**j
    q2=1<<(n.bit_length()-1)
    assert n==50625 and 6*q2<=4*n<7*q2
    pureP=e_log(m,p)+r+1+(r+1)//2
    whole=diff%nmod_poly([1]*p**j,mod)
    first=next((k,int(x)) for k,x in enumerate(whole.coeffs()) if int(x)%p**pureP)
    for h in range(1,j+1):
        q=nmod_poly(sparse_step([1]*p,p**(h-1)),mod)
        assert all(int(x)%p**pureP==0 for x in (diff%q).coeffs())
    assert pureP==5 and first[0]==25 and first[1]%p**5==625
    print(f"pure packet versus separate maximal factors: n={n}, p={p}, "
          f"precision={pureP}, contradiction coefficient={first}, "
          f"reduced mod p^precision={first[1]%p**pureP}")


def vp(n,p):
    assert n
    v=0
    while n%p==0:
        v+=1
        n//=p
    return v,n%p


def prime_by_division(p):
    return p>1 and all(p%i for i in range(2,isqrt(p)+1))


def singular_tower(s,p,j,raw_residue,w1):
    """m=s²<p with tame determinant v=1 and identity unit; r=0, P=2."""
    m=s*s
    assert prime_by_division(p) and p>m and j>=2 and j%2==0
    D=lcm(*range(1,m+1))
    B=fmpz_poly([0]+[D//i for i in range(1,m+1)])
    u=prod(int(fmpz_poly.cyclotomic(d).resultant(B))
           for d in range(2,m+1) if m%d==0)
    assert u%p**2==raw_residue and vp(u,p)[0]==1
    assert int(sum(B.coeffs())%p)==w1 and w1!=0
    n=m*p**j
    pow2=1<<(n.bit_length()-1)
    assert 6*pow2<=4*n<7*pow2
    # Mixed determinant valuation p^j by inverse-pole transfer; pure is a
    # unit already modulo p. The denominator and leading n are restored.
    exact=j-j*(n-1)+p**j
    print(f"strict Q3: m={m} p={p} J={j} n={n} "
          f"mixed-v={p**j} rational-v={exact}")
    assert exact%2
    return exact


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--extended",action="store_true")
    args=ap.parse_args()
    controls=[]
    for m,p in ((5,3),(7,3),(9,5),(9,11),(9,37),(25,3),(25,7),(25,11),(49,3)):
        for j in range(1,5):
            if m*p**j>15000:
                continue
            for r in range(j):
                controls.append(check_precision(m,p,j,r))
    assert all(controls)
    print(f"mixed polynomial comparisons={len(controls)}; all sharp at P+1 "
          "and obstruct raw coefficient precision beyond k; next-digit formula exact")
    c=sum(blocks(m,p,j,r,12) for m,p,j,r in (
        (5,3,3,1),(7,3,3,2),(9,5,3,1),(25,3,4,1),(25,11,2,0),(9,37,2,0)))
    print("independent block-vector comparisons:",c)
    for m,p,j,r in ((5,3,2,0),(7,3,2,1),(9,5,2,0),(9,5,2,1),(25,11,1,0)):
        lo,hi=full_smith(m,p,j,r)
        print("actual Smith repetition",m,p,j,r,
              {k:lo.count(k) for k in sorted(set(lo))},
              {k:hi.count(k) for k in sorted(set(hi))})
    deep_smith_control()
    pure_order_counterexample()
    assert singular_tower(3,37,2,925,25)==-23_269
    singular_tower(5,5741,2,27_384_570,3116)
    singular_tower(7,394367,2,63_238_720_285,354645)
    if args.extended:
        singular_tower(5,169991,8,19_704_506_765,116023)
        singular_tower(7,348419,10,29_999_921_157,34919)


if __name__=="__main__":
    main()
