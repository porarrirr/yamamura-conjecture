"""Exact mixed square-index Phi_d(-2) and actual Band-2 rank controls."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, isqrt, prod
import argparse
import resource
import time

from sympy import Poly, Symbol, cyclotomic_poly, divisors, factorint, isprime, mobius, nextprime, primerange

X=Symbol("X")


def strict_q3(n):
    a=1<<(n.bit_length()-1)
    return 6*a<=4*n<7*a


@cache
def slices(d):
    fac=factorint(d)
    primes=tuple(fac)
    # b=d/e for squarefree e, with sign mu(e).
    return tuple((d//prod(S), (-1)**len(S))
                 for j in range(len(primes)+1) for S in combinations(primes,j))


def atom_mod(d,p):
    num=den=1
    for j,sgn in slices(d):
        v=(pow(2,j,p)+1)%p
        if sgn>0:
            num=num*v%p
        else:
            den=den*v%p
    if not den:
        return None
    return num*pow(den,-1,p)%p


def atom_exact(d):
    num=den=1
    for j,sgn in slices(d):
        if sgn>0: num*=2**j+1
        else: den*=2**j+1
    assert num%den==0
    return num//den


def euler(x,p):
    v=pow(x%p,(p-1)//2,p)
    assert v in (0,1,p-1)
    return -1 if v==p-1 else v


def seed_indices(qs):
    return sorted(prod(Z)**2 for j in range(1,len(qs)+1) for Z in combinations(qs,j))


def seed_budget(d):
    ell=max(factorint(d))
    part=d
    while part%ell==0:part//=ell
    # No exceptional prime; or exceptional candidate has provably even/no
    # overlap with an all-square quotient, and one odd primitive prime.
    ps=factorint(d)
    mixed=len(ps)>1
    return (part>=ell or pow(-2,part,ell)!=1 or ell%8==3
            or (mixed and (ell%5 in (2,3)
                           or euler(pow(2,d//prod(ps),ell)+1,ell)==-1)))


def square_root_gap_checks(limit):
    cases=0
    min_slack=None
    genuine=[]
    for s in range(3,limit+1,2):
        d=s*s
        r=prod(factorint(s))
        t=d//r
        P=Poly(cyclotomic_poly(2*r,X),X)
        m=P.degree()//2
        # Recurrence for sqrt(P) at X=0, independent of the binomial proof.
        cs=[Fraction(1)]
        for j in range(1,m+1):
            cs.append((Fraction(int(P.nth(j)))-sum(cs[i]*cs[j-i] for i in range(1,j)))/2)
        assert P.nth(1) in (-1,1)
        for j in range(1,m+1):
            den=1<<(2*j-j.bit_count())
            assert cs[j].denominator==den
        x=2**t
        truncated=sum(cs[j]*x**(m-j) for j in range(m+1))
        assert all((cs[j]*x**(m-j)).denominator==1 for j in range(m))
        # The two bracketing integers are the ones from the truncated
        # expansion; verify a strict gap for the real atom by exact integers.
        low=truncated.numerator//truncated.denominator
        atom=atom_exact(d)
        assert atom==int(P.eval(x)) and low**2<atom<(low+1)**2
        assert atom%8==1
        if len(factorint(r))>1:
            assert atom%5 in (1,4)
            assert atom%(x*x-1)==1
            # Conservative rational logarithm inequalities used in the paper:
            # 2(t-2m-1)^2 > (3^2)*(m+1) is stronger than needed here.
            assert t>2*m+1 and 2*(t-2*m-1)**2>9*(m+1)
            slack=t-2*m
            min_slack=slack if min_slack is None else min(min_slack,slack)
        if d in (9,225,441,11025):
            genuine.append((d,atom.bit_length(),low.bit_length()))
        cases+=1
    return cases,min_slack,genuine


def rank_insert(bs,x):
    z=x
    while z:
        j=z.bit_length()-1
        if j in bs: z^=bs[j]
        else:
            bs[j]=z
            return True
    return False


def verify_prime(n):
    # Independent deterministic Miller--Rabin for unsigned 64-bit values.
    assert 2<=n<2**64
    if n%2==0:return n==2
    q=n-1;k=0
    while q%2==0:
        q//=2;k+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0:continue
        u=pow(a,q,n)
        if u in (1,n-1):continue
        for _ in range(k-1):
            u=u*u%n
            if u==n-1:break
        else:return False
    return True


@cache
def lucas_cert(n):
    if n<1000:
        return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
    fac=factorint(n-1)
    if prod(p**e for p,e in fac.items())!=n-1 or not all(lucas_cert(p) for p in fac):
        return False
    # An element of order n-1 forces primality.
    return any(pow(a,n-1,n)==1 and all(pow(a,(n-1)//p,n)!=1 for p in fac)
               for a in range(2,1024))


def exceptional_control():
    ell=135433
    assert lucas_cert(ell) and ell%8==1
    f=81
    assert pow(-2,f,ell)==1 and pow(-2,f//3,ell)!=1
    d=f*ell*ell
    # Exact odd nonprimitive factor is ell. The atom itself is necessarily
    # 1 mod 8 at a square index, so mod 8 does not certify the primitive part.
    # An independent mod 5 probe works in this case.
    assert atom_mod(d,5)==1
    v=pow(ell,-1,5)
    assert v==2 and euler(v,5)==-1
    t=d//prod(factorint(d))
    w=(pow(2,t,ell)+1)%ell
    assert t==3656691 and w==3626 and euler(w,ell)==-1
    return (d,ell,v,t,w)


def exact_rank(s,qs,include_full=True,limit=800):
    n=s*s
    assert strict_q3(n) and s%prod(qs)==0
    ds=seed_indices(qs)
    assert all(n%d==0 and seed_budget(d) for d in ds)
    target=len(ds)+include_full
    bs={}
    ps,rows=[],[]
    tries=0
    p=(n//3)
    while tries<limit and len(bs)<target:
        p=int(nextprime(p))
        assert 2*p<=n<3*p and verify_prime(p)
        tries+=1
        vs=[atom_mod(d,p) for d in ds]
        if include_full:
            vs.append((pow(2,n,p)+1)*pow(3,-1,p)%p)
        if any(v in (0,None) for v in vs):
            continue
        mask=sum((euler(v,p)<0)<<i for i,v in enumerate(vs))
        if rank_insert(bs,mask):
            ps.append(p)
            rows.append(mask)
    assert len(bs)==target,(s,target,len(bs),tries)
    assert all(lucas_cert(p) for p in ps)
    return ds,ps,rows,tries


def exact_band_bridge():
    panels=0
    for n in (25,49,81,121,225,441):
        ds=seed_indices(tuple(factorint(isqrt(n))))
        for p in primerange(n//3+1,n//2+1):
            # Independent reduced original pF_n and cyclotomic resultant.
            cs=[0]*(n+1)
            for j in range(1,n+1):
                if j%p==0: cs[n-j]=pow(j//p,-1,p)
            f=Poly.from_list(cs,X,modulus=p)
            for d in ds:
                g=Poly(cyclotomic_poly(d,X),X,modulus=p)
                actual=int(g.resultant(f.rem(g)))%p
                atom=atom_mod(d,p)
                if atom is None: atom=atom_exact(d)%p
                assert actual==atom*pow(2,-g.degree(),p)%p
                panels+=1
    return panels


def marked_anchor(qs):
    P=prod(qs)
    assert all(q%9==1 and q!=19 for q in qs)
    for k in range(1,120000,2):
        s=P*k
        if s%18!=7 or s%19!=5 or not lucas_cert(k):continue
        n=s*s
        if not strict_q3(n):continue
        power=19;e=1
        while power*19<=n:
            power*=19;e+=1
        if not 2*power<=n<3*power:continue
        ds=seed_indices(qs)
        assert all(atom_mod(d,19)==1 for d in ds)
        packet=[d for d in divisors(n) if d>1 and d not in (k,k*k)]
        assert len(packet)==240 and all(atom_mod(d,19)==1 for d in packet)
        assert atom_mod(k,19)==5 and atom_mod(k*k,19)==18
        full=(pow(2,n,19)+1)*pow(3,-1,19)%19
        assert full==14 and euler(full,19)==-1
        return s,e,n
    raise AssertionError("no marked anchor")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--limit",type=int,default=101)
    parser.add_argument("--emit-lean",action="store_true")
    a=parser.parse_args()
    start=time.monotonic()
    print("Square-root gaps:",square_root_gap_checks(a.limit),flush=True)
    print("Direct finite-field resultant bridge:",exact_band_bridge(),flush=True)
    print("Exceptional composite-square atom:",exceptional_control(),flush=True)
    for qs,s in [((5,7,11,13,17),85085),((37,73,109,127),None),
                 ((3,5,7,11,13,17,29),7402395)]:
        if s is None:
            s,e,n=marked_anchor(qs)
            print("Marked anchor:",s,e,n,flush=True)
        ds,ps,rows,tries=exact_rank(s,qs)
        print("Rank",s,s*s,len(rows),tries,"prime endpoints",(ps[0],ps[-1]),flush=True)
        if a.emit_lean:
            print("Primes:",ps,"Lean rows:",rows)
    print("seconds, peak RSS KiB:",time.monotonic()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    main()
