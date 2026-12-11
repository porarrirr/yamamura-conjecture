#!/usr/bin/env python3
"""Exact private-packet certificates with a progression-only prime strip."""
import argparse
import hashlib
import importlib.util
from math import prod
from pathlib import Path
from random import Random
from resource import RUSAGE_SELF, getrusage
from struct import iter_unpack
from subprocess import check_output
from time import monotonic

from flint import nmod_poly
from sympy import isprime, primerange

IDEAL_BLOB = "1231eedd9ecb7de9f6d203d1600c3e324846a083"


def pinned(path, name, blob):
    raw = path.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == blob
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_sieves(exe):
    count=0
    for d,limit in [(d,T) for d in (1,3,5,9,11,83,121,6889)
                              for T in (2,103,577,10009)] + [(121,300001),(1,2200000)]:
        raw=check_output([str(exe),str(d),str(limit)])
        obtained=[p for (p,) in iter_unpack("<Q",raw)]
        exact=[p for p in primerange(2,limit+1) if (p-1)%d==0]
        assert obtained==exact, (d,limit)
        count+=1
    print(f"progression sieve: {count} independent prime-list comparisons",flush=True)


def height_band(n,p):
    a,b = 0,n
    while b>=p:
        a,b = a+1,b//p
    return a,b


def harmonic_mod(n,p):
    a,b=height_band(n,p)
    c=[1 if a==0 else 0,1]
    for i in range(2,b+1):
        c.append(p-(p//i)*c[p%i]%p)
    return nmod_poly(c,p)


def conductor(q,p,top):
    n=q*q
    return nmod_poly([int(i%q==0) for i in range(n-q+1)] if top else [1]*q,p)


def lower_row(q,p):
    """Independent folded critical gcd, unlike the C++ point evaluations."""
    n=q*q
    H=harmonic_mod(n,p)
    return H.gcd(conductor(q,p,False))


def critical_lift(q,p,r,top):
    n=q*q
    m=p*p
    a,b=height_band(n,p)
    z=pow(r,p,m)
    d=n if top else q
    assert pow(z,d,m)==1 and z%p==r and pow(r,d//q,p)!=1
    c=[0]*d
    c[0]=p**a % m
    raw,point=c[0],1
    for i in range(1,n+1):
        u,e=i,0
        while u%p==0:
            u//=p
            e+=1
        term=p**(a-e)*pow(u,-1,m)%m
        point=point*z%m
        raw=(raw+term*point)%m
        c[i%d]=(c[i%d]+term)%m
    grouped=0
    for coefficient in reversed(c):
        grouped=(grouped*z+coefficient)%m
    assert raw==grouped and raw%p==0 and raw
    return raw//p


def upper_dft_roots(q,p,H):
    """All primitive zeros via exact cyclic Bluestein, independently of gcd."""
    n=q*q
    assert (p-1)%n==0 and H.degree()==n
    for g in range(2,p):
        z=pow(g,(p-1)//n,p)
        if pow(z,q,p)!=1:
            break
    assert pow(z,n,p)==1 and pow(z,q,p)!=1
    w=pow(z,(n+1)//2,p)
    zi,wi=pow(z,-1,p),pow(w,-1,p)
    a=[int(c) for c in H.coeffs()]
    a[0]=(a[0]+a.pop())%p
    plus,minus=[1]*n,[1]*n
    for j in range(1,n):
        plus[j]=plus[j-1]*w%p
        minus[j]=minus[j-1]*wi%p
        w=w*z%p
        wi=wi*zi%p
    P=nmod_poly([x*y%p for x,y in zip(a,plus)],p)
    Q=nmod_poly(minus,p)
    product=P*Q
    circular=product.truncate(n)+product.right_shift(n)
    return [pow(z,k,p) for k in range(1,n) if k%q and not circular[k]]


def check_dft():
    random=Random(83)
    count=0
    for q in (3,5,7,11):
        n=q*q
        p=next(p for p in primerange(n+1,5000) if (p-1)%n==0)
        x=nmod_poly([0,1],p)
        primitive=[r for r in range(1,p) if pow(r,n,p)==1 and pow(r,q,p)!=1]
        controls=[x**n-1, x**n-1+(x-primitive[0])*(x-primitive[-1])]
        controls.extend(nmod_poly([random.randrange(p) for _ in range(n)]+[1],p)
                        for _ in range(3))
        for H in controls:
            direct=[r for r in primitive if H(r)==0]
            assert sorted(upper_dft_roots(q,p,H))==direct
            count+=1
    print(f"upper cyclic DFT: {count} direct-evaluation controls",flush=True)


def exact_modular_sweep(exe,q,T,upper_dft=False):
    n=q*q
    lower_raw=check_output([str(exe),str(q),str(T),"lower83"],text=True).splitlines()
    low_rows=[tuple(map(int,r.split())) for r in lower_raw[:-1]]
    assert all(f==1 for _,f in low_rows)
    low_total=int(lower_raw[-1].removeprefix("primes "))
    # Independently check small lower rows, including both sides of n.
    for p in (167,499,997,2657,8467):
        assert isprime(p)
        pp=conductor(q,p,False)
        a,b=height_band(n,p)
        literal=nmod_poly([int(a==0)]+[pow(i,-1,p) for i in range(1,b+1)],p)
        assert literal==harmonic_mod(n,p)
        assert lower_row(q,p)==literal.gcd(pp)
        if p<=T and (p-1)%q==0 and isprime(p):
            assert lower_row(q,p).degree()==dict(low_rows).get(p,0)
    top_raw=check_output([str(exe),str(n),str(T)])
    upper=[]
    for (p,) in iter_unpack("<Q",top_raw):
        assert p>n
        H=harmonic_mod(n,p)
        if upper_dft:
            roots=upper_dft_roots(q,p,H)
            assert len(roots)<=1
            upper.extend((p,r) for r in roots)
            continue
        J=H.gcd(conductor(q,p,True))
        if J.degree()<=0:
            continue
        assert J.degree()==1, (p,J)
        upper.append((p,-int(J[0])%p))

    lower=[]
    for p,_ in low_rows:
        J=lower_row(q,p)
        assert J.degree()==1
        lower.append((p,-int(J[0])%p))
    assert set(p for p,_ in lower).isdisjoint(p for p,_ in upper)
    lifted=[]
    for top, rows in enumerate((lower,upper)):
        for p,r in rows:
            H=harmonic_mod(n,p)
            assert H.gcd(conductor(q,p,not top)).degree()==0
            lifted.append((p,r,critical_lift(q,p,r,top)))
    assert (low_total,len(top_raw)//8)=={83**4:(34802,424),10**9:(619736,7551)}[T]
    print(f"modular support through {T}: {low_total}/{len(top_raw)//8} "
          f"split primes; exact nonzero lift digits {lifted}",flush=True)
    return lifted


def residual_packets(q,lower,upper,ell):
    assert isprime(ell) and all(p%ell for p in lower+upper)
    H=harmonic_mod(q*q,ell)
    lo,hi=(int(conductor(q,ell,t).resultant(H)) for t in (False,True))
    dl=lo*pow(prod(lower),-1,ell)%ell
    dh=hi*pow(prod(upper),-1,ell)%ell
    chars=tuple(pow(d,(ell-1)//2,ell) for d in (dl,dh))
    return (lo,hi),(dl,dh),chars


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--ideal",type=Path,required=True)
    parser.add_argument("--sieve",type=Path,required=True)
    parser.add_argument("--smoke",action="store_true")
    parser.add_argument("--skip-moment-replay",action="store_true",
                        help="reuse the pinned #674 upper odd-sector certificate")
    parser.add_argument("--upper-dft",action="store_true")
    parser.add_argument("--cutoff",type=int,choices=(83**4,10**9),default=10**9)
    args=parser.parse_args()
    t=monotonic()
    ideal=pinned(args.ideal,"yam_ideal",IDEAL_BLOB)
    check_sieves(args.sieve)
    check_dft()
    if args.smoke:
        return

    q=83; n=q*q
    assert isprime(q) and isprime((q-1)//2) and 6*2**12<=4*n<7*2**12
    assert ideal.lower_odd(q,2)==1
    if not args.skip_moment_replay:
        assert ideal.exact(q,2,True)==(1,1)
    rows=exact_modular_sweep(args.sieve,q,args.cutoff,args.upper_dft)
    assert rows==[(167,147,55),(997,798,996),(2657,2655,224),(978239,469002,803435)]
    low=[p for p,_,_ in rows[:3]]
    high=[rows[3][0]]
    assert residual_packets(q,low,high,3)==((1,1),(1,2),(1,2))
    assert residual_packets(q,low,high,11)==((4,4),(10,9),(10,1))
    print("residual Legendre rows (lower,upper): at 3 (+,-), at 11 (-,+)",flush=True)

    for p,r,digit in rows[:3]:
        a,b=height_band(n,p)
        assert a==1 and harmonic_mod(n,p)(1)!=0
        z=pow(r,p,p*p)
        # Term-by-term upper indexing: at any inflation p^(2j), only
        # indices divisible by p^(2j) survive modulo p². Their powers
        # reduce on the same Teichmüller lift and the constant vanishes.
        for j in (1,2,5):
            shift=p**(2*j)
            v=0
            for i in range(1,n+1):
                u,h=i*shift,1+2*j
                while u%p==0:
                    u//=p
                    h-=1
                v=(v+p**h*pow(u,-1,p*p)*pow(z,i*shift,p*p))%(p*p)
            assert v==p*((digit-1)%p)!=0
    # The wild primes can coexist without entering each other's tame period.
    # The common t≡1 construction only needs these finite nondivisibility gates.
    for p,b in ((167,41),(997,6),(2657,2)):
        for v in (167,997,2657):
            assert all(pow(p,f,v)!=1 for f in range(1,b+1))
    print("simultaneous ramified families: all 9 tame-period coprimality gates",flush=True)
    print(f"total {monotonic()-t:.2f} s, peak {getrusage(RUSAGE_SELF).ru_maxrss} KiB",flush=True)


if __name__=="__main__":
    main()
