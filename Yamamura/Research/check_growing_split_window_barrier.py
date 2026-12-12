"""Exact mixed rank / split prime gap fixture for the growing-window theorem."""
from functools import cache
from math import gcd,isqrt,lcm,prod

CERT={12203589777158577512683:(2,3,3,3,11,251,7459,21751,504507467)}

@cache
def prime(p):
    if p not in CERT:
        return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
    fs=CERT[p]
    assert prod(fs)==p-1 and all(prime(r) for r in set(fs))
    return any(pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//r,p)-1,p)==1
           for r in set(fs)) for a in range(2,200))


def band(n,p):
    P=1
    while P*p<=n:
        P*=p
    return n//P


def sign(x,r):
    a=pow(x%r,(r-1)//2,r)
    assert a in (1,r-1)
    return 1 if a==1 else -1


def fixture():
    q=12203589777158577512683
    n=q*q
    assert prime(q) and n==148927603449169339554305840110910727025858489
    M=1<<(n.bit_length()-1)
    assert 3*M<2*n and 4*n<7*M
    aux=(29,11)
    A=lcm(*(r-1 for r in aux))
    assert q%A==3
    assert all(band(n,t)==1 for t in (2,3,5,7))
    assert all(prime(r) and band(n,r)==2 for r in aux)
    for i,r in enumerate(aux):
        l=(pow(2,q,r)+1)*pow(3,-1,r)%r
        u=(pow(2,n,r)+1)*pow((pow(2,q,r)+1)%r,-1,r)%r
        assert (l,u)==(3,57%r)
        assert tuple(sign(x,r) for x in (l,u))==tuple(-1 if i==j else 1 for j in range(2))
    exceptions={
        (2,-1):(193,26),(4,1):(241,32),(6,-1):(313,95),
        (6,1):(337,122),(8,-1):(353,130),
    }
    found=[]
    for k in range(2,11,2):
        for eps in (-1,1):
            old=next((l for l in range(2,k+eps+1)
                      if prime(l) and A%l and (k+eps)%l==0),None)
            if old:
                assert q%old==1
                l=old
            else:
                l,a=exceptions[(k,eps)]
                assert prime(l) and l>A and q%l==a
                assert (k*a*a+eps)%l==0
                found.append((k,eps))
            assert 1<l<k*n+eps and (k*n+eps)%l==0
    assert set(found)==set(exceptions)
    print("strict Q3 rank two and an exact +/- fully split gap through 10n",
          q,n,flush=True)
    q=7307;n=q*q
    for s,k in ((1,102),(-1,20)):
        assert prime(k*n+s)
        print("7307² first",s,k,k*n+s,flush=True)
    # Trial division of each early 32-bit expression uses no factoring oracle.
    assert not any(prime(k*n+1) for k in range(2,102,2))
    assert not any(prime(k*n-1) for k in range(2,20,2))


if __name__=="__main__":
    fixture()
