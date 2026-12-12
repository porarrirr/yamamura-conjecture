"""Exact private prime and screened rational parity rank at 113²."""
from argparse import ArgumentParser
from math import isqrt
from time import monotonic

from flint import fmpz, fmpz_poly, nmod_poly

from check_q113_modular_cross import data


def prime_list(n):
    # Built-in exact bounded sieve; independent of the polynomial screening.
    mask=bytearray(b"\1")*(n+1)
    mask[:2]=b"\0\0"
    for p in range(2,isqrt(n)+1):
        if mask[p]:
            mask[p*p:n+1:p]=b"\0"*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if mask[p]]


def split_prime_sieve(q,cut):
    m=(cut-1)//q
    flags=bytearray(b"\1")*(m+1)
    flags[0]=0
    for l in prime_list(isqrt(cut)):
        if l==q:continue
        k=-pow(q,-1,l)%l
        flags[k:m+1:l]=b"\0"*((m-k)//l+1)
        if l%q==1:
            flags[(l-1)//q]=1  # do not cross out the prime l itself
    return (q*k+1 for k in range(1,m+1) if flags[k])


def product_tree(xs):
    if not xs:return fmpz(1)
    if len(xs)==1:return fmpz(xs[0])
    h=len(xs)//2
    return product_tree(xs[:h])*product_tree(xs[h:])


def lower_sieve(q,c,cut):
    # #723 proves all lower prime factors split; this finite sieve then
    # accounts for the entire lower support through cut, not only witnesses.
    P=fmpz_poly([1]*q)
    coefficients=[fmpz(0) for _ in range(q)]
    for i,v in enumerate(c):coefficients[i%q]+=v
    W=P.resultant(fmpz_poly(coefficients))
    assert W.bit_length()==2065898
    assert list(split_prime_sieve(q,18000))==[p for p in prime_list(18000) if p%q==1]
    hits=[]
    batch=[]
    def process(B):
        if not B:return
        h=W.gcd(product_tree(B))
        if h==1:return
        for p in B:
            if h%p!=0:continue
            a=0
            v=W
            while v%p==0:
                a+=1
                v//=p
            hits.append((p,a))
    count=0
    for p in split_prime_sieve(q,cut):
        count+=1
        batch.append(p)
        if len(batch)==4096:
            process(batch)
            batch=[]
    process(batch)
    print("lower split-prime sieve",cut,count,hits,flush=True)
    if cut==10**9:
        assert count==454035 and hits==[(227,1),(8878411,1)]
        V=W//(227*8878411)
        assert V%12791==3292 and not V.is_square()


def main(cut=None):
    start=monotonic()
    q=113
    n,c=data(q)
    P1=[1]*q
    P2=[int(i%q==0) for i in range(n-q+1)]
    lower,upper=[],[]
    for p in prime_list(n):
        A=nmod_poly([int(t%p) for t in c],p)
        d1=nmod_poly(P1,p).gcd(A).degree()
        d2=nmod_poly(P2,p).gcd(A).degree()
        if d1:lower.append((p,d1))
        if d2:upper.append((p,d2))
        if p==q:
            assert A.degree()==0
            continue
        # Independent sparse reduction at p, exploiting that n is prime to p.
        e=p
        while e*p<=n:e*=p
        b=n//e
        T=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
        X=nmod_poly([0,1],p)
        Z=X.pow_mod(q,T)
        W=nmod_poly([1],p)
        D=W
        for _ in range(1,q):
            W=W*Z%T
            D+=W
        assert D.gcd(T).degree()==d2
        assert nmod_poly(P1,p).gcd(T).degree()==d1
    assert lower==[(227,1)] and upper==[]
    print("complete below-degree support",lower,upper,flush=True)

    # Direct full critical gcd and integer Hensel lift, including p=227.
    for p,x,d in ((227,136,176), (8878411,7201161,6875715)):
        assert all(p%l for l in prime_list(isqrt(p)))
        A=nmod_poly([int(t%p) for t in c],p)
        H=nmod_poly([1]*n,p)
        G=H.gcd(A)
        assert G.degree()==1
        a=int(-G[0])%p
        assert a==x and a!=1 and pow(a,q,p)==1
        m=p*p
        y=(a-p*((pow(a,q,m)-1)//p)*pow(q*pow(a,q-1,p),-1,p))%m
        assert pow(y,q,m)==1 and y%p==a
        z=fmpz(0)
        for t in reversed(c):z=(z*y+t)%m
        assert z==d*p
        print("direct full depth one",p,a,y,d,flush=True)

    expected=((12781,8642,8534,0,1),(12791,3292,8043,1,0))
    for r,el,eu,bl,bu in expected:
        A=nmod_poly([int(t%r) for t in c],r)
        l=int(nmod_poly(P1,r).resultant(A))*pow(227*8878411,-1,r)%r
        u=int(nmod_poly(P2,r).resultant(A))%r
        assert (l,u)==(el,eu)
        assert tuple(int(pow(z,(r-1)//2,r)==r-1) for z in (l,u))==(bl,bu)
    print("independent screened rows",expected,flush=True)
    if cut is not None:lower_sieve(q,c,cut)
    print("elapsed",round(monotonic()-start,3),flush=True)


if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("--lower-sieve",type=int)
    main(ap.parse_args().lower_sieve)
