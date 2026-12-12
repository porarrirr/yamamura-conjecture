#!/usr/bin/env python3
"""Extract complete prime-power overlap from modular relative cubic norms."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from math import gcd, lcm
from pathlib import Path
from random import Random
from runpy import run_path
from time import monotonic
from resource import getrusage, RUSAGE_SELF

from flint import fmpz, fmpz_poly as Z, nmod_poly
from sympy import Symbol, cyclotomic_poly, divisors

TENSOR_SHA = '3aeb4b281f2195439d982e22b2e7f333afeb312ea118f28ef8ff38ecaef9ed30'
CENSUS_SHA = '1f316f4a38f399338a3e56f3900b1706c52a19fcaa819632ade51f8c5aea425b'
t0=monotonic()
def msg(*x):
    print(round(monotonic()-t0,3),*x,flush=True)


def strip(x,y):
    """Keep the full part of x prime to y, without factoring either."""
    z=y
    while (g:=x.gcd(z))>1:
        x//=g
        z=g
    return x


def exact_overlap(M,evaluate,*,trace=False):
    """Extract the full V part supported on M, even if v_p(V)>v_p(M)."""
    M=fmpz(M)
    assert M>0
    resolved=fmpz(1)
    count=0
    while M>1:
        count+=1
        v=evaluate(M)
        assert 0<=v<M
        g=M.gcd(v)
        unresolved=strip(g,M//g)
        certified=g//unresolved
        assert certified.gcd(unresolved)==1
        resolved*=certified
        if trace:
            msg('overlap round',count,'modulus bits',M.bit_length(),
                'partial gcd',str(g) if g.bit_length()<160 else 'large',
                'next carrier',str(unresolved) if unresolved.bit_length()<160 else 'large')
        M=unresolved**2
    return resolved,count


def lift_root(root,old,new,d):
    """Lift an unramified dth root from an arbitrary divisor old of new."""
    assert old>1 and new%old==0 and gcd(d,int(new))==1
    assert pow(root,d,old)==1
    # Square the known precision and intersect with the requested modulus.
    while old<new:
        mod=(old**2).gcd(new)
        assert mod>old
        z=pow(root,d-1,mod)
        root=(root-(z*root-1)*pow(d*z,-1,mod))%mod
        assert pow(root,d,mod)==1
        old=mod
    return root


def cubic(u,v,w,b,M):
    return (u**3+b*v**3+b*b*w**3-3*b*u*v*w)%M


def quadratic_without_low(u,v,w,y,M):
    # (X³-y³)/(X-y)=X²+yX+y². No division by A(y).
    U=(u-w*y*y)%M
    V=(v-w*y)%M
    return (U*U-y*U*V+y*y*V*V)%M


def sections(n,d,L):
    return tuple([ # A(X)=U(X³)+XV(X³)+X²W(X³), modulo X^(3d)-1.
        L if r==0 and j==0 else fmpz(0) for j in range(d)]
        for r in range(3))


def actual_sections(n,d,L):
    rows=sections(n,d,fmpz(L))
    for k in range(1,n+1):
        rows[k%3][(k//3)%d]+=L//k
    return rows


def relative_at_root(rows,d,root,M):
    assert pow(root,d,M)==1
    assert all((pow(root,d//p,M)-1).gcd(M)==1 for p in prime_divisors(d))
    ps=[fmpz(1)]
    for j in range(1,d):
        ps.append(ps[-1]*root%M)
    z=fmpz(1)
    for j in range(1,d):
        if gcd(j,d)>1:
            continue
        # Dot products involve one much shorter harmonic numerator versus the
        # high-precision parent power. No q²-degree polynomial is constructed.
        u,v,w=[sum(c*ps[(j*k)%d] for k,c in enumerate(row))%M for row in rows]
        b=ps[j]
        if d%3==0:
            term=cubic(u,v,w,b,M)
        else:
            term=quadratic_without_low(u,v,w,ps[j*pow(3,-1,d)%d],M)
        z=z*term%M
    return z


def prime_divisors(d):
    return [int(k) for k in divisors(d) if len(divisors(k))==2]


def lift_evaluator(rows,d,base,root):
    def evaluate(M):
        m=base.gcd(M)
        assert m>1
        x=lift_root(root%m,m,M,d)
        return relative_at_root(rows,d,x,M)
    return evaluate


def lower(n,d,L):
    a=H['harmonic'](n,d,L)
    return H['norm'](d,(a,Z([1]),Z([0,1])))


def small_modulus_evaluator(rows,d):
    """Use only the upper norm of reduced coefficients; no root needed."""
    X=Symbol('X')
    f=Z(list(map(int,reversed(cyclotomic_poly(3*d,X,polys=True).all_coeffs()))))
    def evaluate(M):
        a=Z([rows[i%3][i//3]%M for i in range(3*d)])%f
        return f.resultant(a)%M
    return evaluate


def actual(n,d):
    L=lcm(*range(1,n+1))
    rows=actual_sections(n,d,L)
    W,J,Jx=lower(n,d,L)
    g=strip(W,fmpz(2*n))
    good=strip(g,J)
    omitted=g//good
    r=Jx*pow(J,-1,good)%good
    assert pow(r,d,good)==1 and all((pow(r,d//p,good)-1).gcd(good)==1
                                    for p in prime_divisors(d))
    ev=lift_evaluator(rows,d,good,r)
    msg('actual',n,d,'W/good/omitted bit lengths',W.bit_length(),good.bit_length(),omitted.bit_length())
    c,num=exact_overlap(good,ev,trace=True)
    assert c>0 and omitted.bit_length()<=64
    # c is the full valuation projection, not merely gcd(W,V).
    bad,nb=exact_overlap(omitted,small_modulus_evaluator(rows,d),trace=True)
    upper=c*bad
    both=g//strip(g,upper)
    msg('complete tame upper component',upper,'singleton / remaining rounds',num,nb,
        'lower on shared support',both,'combined retained component square?',
        (g*upper).is_square())
    return upper,both,omitted,g,rows


def direct_small_norm(n,d):
    L=lcm(*range(1,n+1))
    X=Symbol('X')
    f=Z(list(map(int,reversed(cyclotomic_poly(d,X,polys=True).all_coeffs()))))
    return f.resultant(H['harmonic'](n,d,L))


def check_synthetic():
    rng=Random(194721)
    total=0
    for primes in ((3,5,7),(11,13,17),(19,31,43),(109,151,379)):
        for _ in range(64):
            aa=[rng.randrange(7) for p in primes]
            bb=[rng.randrange(15) for p in primes]
            A=1
            B=113
            expected=1
            for p,a,b in zip(primes,aa,bb):
                A*=p**a
                B*=p**b
                if a:expected*=p**b
            g,k=exact_overlap(A,lambda m:B%m)
            assert g==expected
            total+=1
    # Saturation ambiguity: identical first gcd, distinct true parity.
    assert gcd(109,109)==gcd(109,109**2)==109
    assert exact_overlap(109,lambda M:109%M)[0]==109
    assert exact_overlap(109,lambda M:109**2%M)[0]==109**2
    msg('independent factorized control rows',total)


def check_binomials():
    rng=Random(32721)
    count=0
    for (d,p,r,a,b) in ((3,7,13,2,4),(7,29,43,7,35),(9,19,37,4,16),(21,43,127,15,44)):
        # Obtain primitive roots of the desired order in each residue field.
        def prim(l):
            return next(fmpz(i) for i in range(2,l) if pow(i,d,l)==1 and
                        all(pow(i,d//k,l)!=1 for k in prime_divisors(d)))
        a,b=prim(p),prim(r)
        M=fmpz(p*r)
        root=a+p*((b-a)*pow(p,-1,r)%r)
        M2=M*M
        actual_root=lift_root(root,M,M2,d)
        X=Symbol('X')
        target=Z(list(map(int,reversed(cyclotomic_poly(3*d,X,polys=True).all_coeffs()))))
        for _ in range(8):
            A=[rng.randrange(-100,100) for i in range(3*d)]
            rows=tuple([fmpz(A[i]) for i in range(j,3*d,3)] for j in range(3))
            got=relative_at_root(rows,d,actual_root,M2)
            assert got==target.resultant(Z(A))%M2
            count+=1
    msg('independent direct upper resultant controls',count)


def actual_low_census(path):
    assert sha256(path.read_bytes()).hexdigest()==CENSUS_SHA
    C=run_path(str(path))
    n=315**2
    count,degree,rows=C['census'](n)
    assert count==9524
    assert set(rows)=={127,379,22051}
    assert rows[127][:4]==(True,(-1,1),2,124)
    assert rows[379][:4]==(True,(1,1),2,81)
    assert rows[22051][:4]==(False,(1,-1),2,16030)
    assert degree[7]==(0,(1,0),0,3,False,(1,1))


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('tensor',type=Path)
    parser.add_argument('--cases',nargs='*',default=["231:7","315:63"])
    parser.add_argument('--census-helper',type=Path)
    args=parser.parse_args()
    assert sha256(args.tensor.read_bytes()).hexdigest()==TENSOR_SHA
    H=run_path(str(args.tensor))
    check_synthetic()
    check_binomials()
    for pair in args.cases:
        s,d=map(int,pair.split(':'))
        c,b,omitted,good,_=actual(s*s,d)
        if (s,d)==(231,7):
            assert (c,b,omitted)==(43,43,1)
        if (s,d)==(315,63):
            assert (c,b,omitted)==(379,379,127**2)
    if args.census_helper:
        actual_low_census(args.census_helper)
    msg('peak RSS KiB',getrusage(RUSAGE_SELF).ru_maxrss)
