#!/usr/bin/env python3
"""Exact finite anchors for the simultaneous rank/negative-row recurrence."""
from functools import lru_cache
from math import gcd, isqrt
from sympy import factorint

EXAMPLES = [
    (31, 11, 5, 83607, (3,5),
     (2796052261,2796052549,2796053149,2796053639)),
    (233, 59, 29, 512271166867, (3,5,7),
     (104968699361311103438509,104968699361311103438821,
      104968699361311103438951,104968699361311103442301)),
]


@lru_cache(None)
def certify_prime(p):
    if p<10000:
        assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
        return
    fac={int(l):int(a) for l,a in factorint(p-1).items()}
    acc=1
    for l,a in fac.items():
        certify_prime(l)
        acc*=l**a
    assert acc==p-1
    assert any(pow(b,p-1,p)==1 and
               all(gcd(pow(b,(p-1)//l,p)-1,p)==1 for l in fac)
               for b in range(2,300))


def geom(a,n,p):
    if a==1:
        return n%p
    return (pow(a,n%(p-1),p)-1)*pow(a-1,-1,p)%p


def geom_doubling(a,n,p):
    # Independent geometric evaluation: for a!=1, reduce the sum length
    # modulo p-1 only after establishing the prime and the nontrivial base.
    if a==1:
        return n%p
    s,u=0,1
    for b in bin(n%(p-1))[2:]:
        s=s*(1+u)%p
        u=u*u%p
        if b=="1":
            s=(s+u)%p
            u=u*a%p
    return s


def chi(x,p):
    v=pow(x,(p-1)//2,p)
    assert v in (1,p-1)
    return int(v!=1)


def bits(q,n,p,r,independent=False):
    a=p-2
    B=[geom(a,n,p)]
    if independent:
        assert B[0]==geom_doubling(a,n,p)
    for _ in range(r):
        z=geom(a,q,p)
        if independent:
            assert z==geom_doubling(a,q,p)
        B.append(z)
        a=pow(a,q,p)
    # Last bit is the actual full discriminant unit sign, not a prefix.
    return sum(chi(z,p)<<j for j,z in enumerate(B[1:]+B[:1]))


def high_power(n,p):
    P=1
    while P*p<=n:
        P*=p
    return P


def in_q3(n):
    d=2**(n.bit_length()-1)
    return 6*d<4*n<7*d


def rank(rows):
    R={}
    for v in rows:
        while v and v.bit_length() in R:
            v^=R[v.bit_length()]
        if v:
            R[v.bit_length()]=v
    return len(R)


def verify_example(q,p0,l,s,bank,probes):
    primes=(p0,)+probes
    for p in (q,l)+bank+primes:
        certify_prime(p)
    assert q%l==1 and p0%4==3 and pow(p0-2,l,p0)==1 and p0-2!=1
    assert (p0-1)%l==0 and s*s%l==l-1
    assert s%2==1 and s*s%q**len(probes)==0
    assert all(s%p and p!=q for p in primes)
    for p in primes:
        assert all(chi(a,p)==0 for a in bank)
    assert all(chi(p-2,p)==1 for p in probes)
    n=s*s
    assert in_q3(n)
    aligned=[high_power(n,p) for p in primes]
    assert all(2*x<n<3*x for x in aligned)
    start=[bits(q,n,p,len(probes),True) for p in primes]
    assert start[0]==1<<len(probes)
    assert rank(start)==1+len(probes)
    assert all(any((v&w).bit_count()%2 for v in start) for w in range(1,1<<(1+len(probes))))
    hits=[]
    total=len(probes)+1
    for k in range(1,10001):
        n*=q*q
        for i,p in enumerate(primes):
            while aligned[i]*p<=n:
                aligned[i]*=p
        if in_q3(n) and all(2*x<n<3*x for x in aligned):
            assert n%l==l-1
            rows=[bits(q,n,p,len(probes),True) for p in primes]
            assert rows[0]==1<<len(probes) and rank(rows)==total
            hits.append(k)
    print(q,"anchor",s*s,"rows",start,"rank",total,
          "additional exact returns through 10000",len(hits),"first",hits[:5])
    return len(hits),tuple(start)


def affine_controls():
    controls=0
    for n in range(1,8):
        for w in range(1,1<<n):
            for sign in (0,1):
                vectors=[x for x in range(1<<n) if (x&w).bit_count()%2==sign]
                assert rank(vectors)>=n-1
                controls+=1
    print("exceptional affine controls",controls)


if __name__=="__main__":
    affine_controls()
    for x in EXAMPLES:
        verify_example(*x)
