"""Exact complement pairing and finite independent prime panel."""
from collections import Counter
from fractions import Fraction
from functools import reduce
from operator import mul
from math import gcd, isqrt
from flint import fmpz_mod_poly_ctx
from sympy import factorint, n_order, primerange, sqrt_mod
from sympy.ntheory.modular import crt


def square_root_minus_one(d):
    mods=[p**e for p,e in factorint(d).items()]
    roots=[int(sqrt_mod(-1,a)) for a in mods]
    return int(crt(mods,roots)[0])


def geometric(n,p):
    return ((pow(-2,n,p)-1)*pow(-3,-1,p))%p


def euler(a,p):
    x=pow(a,(p-1)//2,p)
    return 0 if x==0 else 1 if x==1 else -1


def normalized(q,p):
    """Actual full normalized residue when p is at leading Band 2."""
    n=q*q
    return n*pow(2,1-n,p)*geometric(n,p)%p


def alternate(q,p):
    n=q*q
    C=fmpz_mod_poly_ctx(p)
    x=C.gen()
    H=x+x*x*pow(2,-1,p)
    rem=(x.pow_mod(n,H*(x-1))-1)//(x-1)
    # n odd: swapping H and S_n has positive resultant sign.
    return (n*pow(2,1-n,p)*int(H.monic().resultant(rem)))%p


def local_tables():
    checks=good_primes=0
    for p in primerange(5,800):
        if p%8!=3:
            continue
        d=int(n_order(p-2,p))
        if d==1 or any(q%4!=1 for q in factorint(d)):
            continue
        good_primes+=1
        i=square_root_minus_one(d)
        assert i*i%d==d-1 and gcd(i,d)==1
        signs=Counter(); sign_units=Counter()
        singular=sum(x*x%d==0 for x in range(d))
        for q in range(d):
            a=geometric(q*q,p)
            b=geometric((i*q)**2,p)
            assert b==-a*pow(-2,-q*q,p)%p
            a,b=euler(a,p),euler(b,p)
            assert a==-b
            checks+=1
            signs[a]+=1
            if gcd(q,d)==1:
                sign_units[a]+=1
        assert signs[1]==signs[-1] and signs[0]==singular
        assert sign_units[1]==sign_units[-1] and sign_units[0]==0
    print("paired local table controls",good_primes,checks)


def flags(n):
    a=bytearray(b"\1")*(n+1)
    a[:2]=b"\0\0"
    for d in range(2,isqrt(n)+1):
        if a[d]:
            a[d*d:n+1:d]=b"\0"*(((n-d*d)//d)+1)
    return a


def panel(K=25,R=1024):
    N=1<<K
    lo=(3*N+4)//5; hi=7*N//10
    a=flags(hi)
    ps=[p for p in range(lo+((3-lo)%8),hi+1,8)
        if a[p] and a[(p-1)//2]][:R]
    assert len(ps)==R and len(set(ps))==R
    ds=[(p-1)//2 for p in ps]
    for p,d in zip(ps,ds):
        # Independent primality certificates by trial division on the panel.
        assert all(p%c for c in range(2,isqrt(p)+1))
        assert all(d%c for c in range(2,isqrt(d)+1))
        assert d%4==1 and pow(-2,d,p)==1 and (-2)%p!=1
        i=int(sqrt_mod(-1,d))
        assert i*i%d==d-1
        assert 3*N<=5*p and 10*p<=7*N
        assert 4*p<3*N and 7*N<12*p
    assert len(set(ps+ds))==2*R
    scaled=reduce(mul,(Fraction(p*d+p+d-1,p*d) for p,d in zip(ps,ds)),Fraction(1))
    assert scaled<Fraction(1001,1000)
    g=isqrt(3*N//2-1)+1
    h=isqrt(7*N//4-1)
    neg_count=Counter()
    found={}
    for q in range(g|1,h+1,2):
        n=q*q
        assert all(2*p<=n<3*p and gcd(q,p*d)==1 for p,d in zip(ps,ds))
        for p in ps:
            z=normalized(q,p)
            if euler(z,p)==-1:
                assert z==alternate(q,p)
                found[q]=p
                neg_count[p]+=1
                break
    print("panel",K,R,"prime range",ps[0],ps[-1],"scaled odd-root failure bound",float(scaled))
    print("seed full odd-square coverage",len(found),"/",len(range(g|1,h+1,2)),
          "distinct selected witnesses",len(neg_count))
    assert len(found)==len(range(g|1,h+1,2))
    print("first probes and one minus-one root for each",
          [(p,d,int(sqrt_mod(-1,d))) for p,d in list(zip(ps,ds))[:8]])


if __name__=="__main__":
    local_tables()
    panel()
