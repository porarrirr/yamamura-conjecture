"""Exact special-gap certificates for the proper torsion quadruple cut."""
from itertools import combinations_with_replacement
from math import gcd, isqrt, prod
import platform
import resource
import time

import sympy as sp

X = sp.Symbol("X")
Z = sp.Poly(X, X, domain=sp.ZZ)
S = Z.set_domain(sp.QQ)


def power_sum(e, S, P):
    a, b = 2*S**0, S
    for _ in range(e):
        a, b = b, S*b-P*a
    return a


def homogeneous_eval(f, u, v, mod=None):
    ans, vp = 0*u, u**0
    for c in f.all_coeffs():
        ans, vp = u*ans + int(c)*vp, v*vp
        if mod is not None:
            ans, vp = ans.rem(mod, auto=False), vp.rem(mod, auto=False)
    return ans


def prime_by_trial(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1)
                        if d==2 or d%2==1)


def gap_six():
    P = S**2-sp.Rational(9,2)*S+3
    F = 1+(2*S-9)*P
    W = power_sum(6,S,P)
    second_moment = 2*W**2-9*W*F**2+6*F**4-2*P**6
    double = S**2-6*S+4
    assert S**2-4*P == -3*double
    f = second_moment.exquo(double).mul_ground(sp.Rational(32,3)).set_domain(sp.ZZ)
    assert f.degree()==10 and f.LC()==320 and f.TC()==8199376
    N,D = (4*W).set_domain(sp.ZZ),(4*F**2).set_domain(sp.ZZ)
    assert N.degree()==D.degree()==6
    r1 = abs(int(f.resultant(homogeneous_eval(f,N,D))))
    assert r1
    M = r1
    for p in (2,3,5):
        while M%p==0:
            M//=p
    # Monic quotient over Z/M; LC(f)=320 is a unit after the exclusions.
    mod = f.set_modulus(M).mul_ground(pow(int(f.LC()),-1,M))
    u,v = Z.set_modulus(M),sp.Poly(1,X,modulus=M)
    for _ in range(2):
        u,v = homogeneous_eval(N,u,v,mod), homogeneous_eval(D,u,v,mod)
    composed = homogeneous_eval(f,u,v,mod).set_domain(sp.ZZ)
    r2 = abs(int(f.resultant(composed)))
    final = gcd(M,r2)
    factors = {
        7:8, 11:5, 31:1, 41:6, 71:6, 79:3, 181:4, 251:3,
        6761:1, 55126494767:1,
    }
    assert all(prime_by_trial(p) for p in factors)
    assert prod(p**e for p,e in factors.items())==final
    primes = [p for p in factors if p>7]
    squares = [(p-6,p) for p in primes if isqrt(p-6)**2==p-6]
    assert squares==[(25,31)]
    print("gap 6 bits raw/stripped/iterated",r1.bit_length(),M.bit_length(),
          final.bit_length(),"candidate primes",list(factors),flush=True)


def powerrem(base,n,mod):
    acc = base**0
    while n:
        if n&1:
            acc=(acc*base).rem(mod)
        base=(base*base).rem(mod)
        n//=2
    return acc


def exact_anchors():
    # Gap 4 proper collision in F_(19^2): 1+1=c+(2-c).
    p,n=19,15
    mod=sp.Poly(X**2-2*X+7,X,modulus=p)
    xi=Z.set_modulus(p)
    assert mod.is_irreducible
    assert powerrem(xi,n,mod).is_one and powerrem(2-xi,n,mod).is_one
    assert not any((xi-t).rem(mod).is_zero for t in (0,1,2))
    # Gap 6 only odd-square survivor from the numerical support.
    p,n=31,25
    assert pow(p,5,n)==1 and p%n!=1 and (p-1)%5==0
    h=[pow(2,i,31) for i in range(5)]
    assert sorted(h)==[1,2,4,8,16] and pow(2,5,31)==1
    sums=[(a+b)%31 for a,b in combinations_with_replacement(h,2)]
    assert len(set(sums))==15
    mod=sp.Poly(X**5-2,X,modulus=31)
    assert mod.is_irreducible
    xi=Z.set_modulus(31)
    roots=[powerrem(xi,j,mod) for j in range(n)]
    sums=[a+b for a,b in combinations_with_replacement(roots,2)]
    keys=[tuple(int(c)%31 for c in r.all_coeffs()) for r in sums]
    assert len(set(keys))==len(keys)==325
    # g4 characteristic cut, and its square exclusion.
    assert 84550==2*5**2*19*89 and all(prime_by_trial(q) for q in (5,19,89))
    assert all(isqrt(q-4)**2 != q-4 for q in (19,89))
    # A genuinely unrelated signed cross-ratio edge exists with larger gap.
    p,n=43,21
    h=[x for x in range(1,p) if pow(x,n,p)==1]
    unrelated=None
    for x in h[1:]:
        t=(1-x)%p
        orb={x,pow(x,-1,p),t,pow(t,-1,p),-t*pow(x,-1,p)%p,-x*pow(t,-1,p)%p}
        for y in h[1:]:
            if y not in orb:
                w=(1-y)*pow(t,-1,p)%p
                if pow(w,n,p)==1:
                    unrelated=(x,y,w)
                    break
        if unrelated:
            break
    assert unrelated is not None
    x,y,w=unrelated
    assert (1+x*w-y-w)%p==0
    # The actual cancelling roots of #615 meet the signed version as well.
    p,n,x,y=919,459,462,612
    w=(1-y)*pow(1-x,-1,p)%p
    assert w==101 and pow(w,n,p)==p-1
    z=(-w)%p
    assert all(pow(v,n,p)==1 for v in (x,y,z))
    assert (1+z-y-x*z)%p==0 and {1,z}!={y,x*z%p}
    print("p=31 pair sums",len(keys),"unrelated proper pair in F_43",unrelated,
          "signed ratio at the actual cancelling pair",w,flush=True)


def split_controls():
    trials=proper=0
    for p in sp.primerange(5,420):
        for g in (2,4,6):
            n=p-g
            if n<3:
                continue
            h=[x for x in range(1,p) if pow(x,n,p)==1]
            table={}
            for a,b in combinations_with_replacement(h,2):
                trials+=1
                z=(a+b)%p
                if z in table:
                    c,d=table[z]
                    assert {a,b}!={c,d}
                    assert g!=2 and (g!=4 or p in (19,89))
                    assert g!=6 or p in (7,11,31,41,71,79,181,251,6761,55126494767)
                    proper += 1
                table[z]=(a,b)
    print("split pair-sum controls",trials,"proper repeats",proper)


if __name__=="__main__":
    t=time.monotonic()
    print("Python",platform.python_version(),"SymPy",sp.__version__)
    gap_six()
    exact_anchors()
    split_controls()
    print("elapsed",round(time.monotonic()-t,2),"RSS KiB",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
