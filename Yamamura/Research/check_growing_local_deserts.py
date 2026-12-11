"""Construct and verify a strict-Q3 local-square desert by exact field arithmetic."""
import argparse
import sys
sys.set_int_max_str_digits(0)
from hashlib import sha256
from math import isqrt, lcm, log2, prod
from time import monotonic
import resource
import flint
import sympy as sp
from flint import nmod_poly


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))


def band(n, p):
    e = int((n.bit_length()-1) / log2(p))
    v = p**e
    while v > n:
        v //= p
        e -= 1
    while p*v <= n:
        v *= p
        e += 1
    b = n//v
    assert 1 <= b < p and v == p**e
    return b, e, v


def harmonic(p, b):
    return nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)


def find_period(p,b):
    x = nmod_poly([0,1],p)
    h = harmonic(p,b)
    lead, factors = h.factor()
    assert h == int(lead)*prod(f**m for f,m in factors)
    period = lcm(p,p-1)
    radical = nmod_poly([1],p)
    for f,_ in factors:
        if f == x:
            continue
        radical *= f
        z = p**f.degree()-1
        period = lcm(period,z)
        assert x.pow_mod(z,f) == 1
    # Separate verification via the full product and a single order identity.
    if radical.degree()>0:
        assert x.pow_mod(period,radical) == 1
    assert int(lead)*b%p==1
    return period, max([0]+[f.degree() for f,_ in factors])


def normalized_residue(n,p):
    b,e,_ = band(n,p)
    x = nmod_poly([0,1],p)
    h = harmonic(p,b)
    # Reducing modulo H*(X-1) retains the quotient even at X=1
    # and works in the presence of repeated harmonic roots.
    t = x.pow_mod(n,h*(x-1)) - 1
    q,r = divmod(t,x-1)
    assert r.is_zero()
    ang = pow(pow(b,-1,p),n-1,p)*int((b*h).resultant(q))%p
    return ang, e


def construct(k,y):
    N = 1 << k
    ref = 13*N//8
    lo, hi = 3*N//2, 7*N//4
    allrows = []
    M = 2
    for p in filter(prime,range(3,y+1,2)):
        b,e,v=band(ref,p)
        lo=max(lo,b*v)
        hi=min(hi,(b+1)*v)
        period,f=find_period(p,b)
        M=lcm(M,period)
        allrows.append((p,b,e,period,f))
    assert lo<=ref<hi
    a,b=isqrt(lo-1)+1,isqrt(hi-1)
    t=(a+M-2)//M
    s=1+t*M
    assert a<=s<=b, (M.bit_length(),(b-a).bit_length())
    n=s*s
    for p,d,e,period,_ in allrows:
        assert band(n,p)[:2]==(d,e) and s%period==1 and n%p==1
        assert n%(p-1)==1 and pow(d,n-1,p)==1
    assert n%2==1 and 3*N//2<=n<7*N//4
    return s,n,M,a,b,allrows


def direct_controls():
    for p in [3,5,7,11,13,17,19,23,31]:
        for s in range(7,46,2):
            n=s*s
            _,e,v=band(n,p)
            norm,ee=normalized_residue(n,p)
            assert e==ee and e>0
            coeff = [0]+[pow(j//v,-1,p) if j%v==0 else 0
                         for j in range(1,n+1)]
            h=nmod_poly(coeff,p)
            S=nmod_poly([1]*n,p)
            assert norm==int(h.resultant(S))
    return 180


def dyadic_controls():
    x=sp.Symbol("x")
    H=sp.Poly(4*x+2*x**2+4*x**3+x**4+4*x**5+6*x**6,x)
    count=0
    for k in range(3,11):
        N=1<<k
        for n in sorted({(3*N//2)|1,(7*N//4-1)|1}):
            assert 3*N//2<=n<7*N//4
            gn=sp.Poly.from_list([1]*n,x)
            assert int(gn.resultant(H))%8==1
            count+=1
    return count


def digest(n):
    return sha256(n.to_bytes((n.bit_length()+7)//8,"big")).hexdigest()


def main():
    args=argparse.ArgumentParser()
    args.add_argument("--k",type=int,default=250000)
    args.add_argument("--through",type=int,default=997)
    a=args.parse_args()
    start=monotonic()
    m=direct_controls()
    d=dyadic_controls()
    s,n,M,lo,hi,rows=construct(a.k,a.through)
    print("prime prefix",1+len(rows),"modulus bits",M.bit_length(),"root bits",s.bit_length(),
          "cell roots", (hi-lo+1).bit_length(),"progression count bits",((hi-s)//M+1).bit_length(), flush=True)
    print("root sha256",digest(s),"modulus sha256",digest(M),"max degree",max(r[4] for r in rows),flush=True)
    if a.k <= 10000:
        assert all(normalized_residue(n,p)==(1,e) for p,_,e,_,_ in rows)
        print("direct normalized residues at all",len(rows),"odd prefix primes: 1")
    rescue=None
    for p in filter(prime,range(a.through+1,a.through+30000)):
        b,e,_=band(n,p)
        if b!=2:
            continue
        u=(1-pow(-2,n,p))*pow(3,-1,p)%p
        if pow(u,(p-1)//2,p)==p-1:
            exact,ee=normalized_residue(n,p)
            assert ee==e and pow(exact,(p-1)//2,p)==p-1
            rescue=(p,b,e,u,exact)
            break
    assert rescue is not None
    print("rescue p,b,e,raw,normalized",rescue, "dense odd/dyadic controls",m,d)
    print("FLINT",flint.__version__,"seconds",monotonic()-start,
          "peak KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    main()

