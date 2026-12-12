"""Exact hard-orientation fixture and finite controls for the mod-four gate."""
from functools import cache
from itertools import product
from math import gcd, isqrt, lcm, prod

from flint import nmod_poly
from sympy import n_order, primerange

Q=180740441592181508729
R=22592555199022688591
CERT={
    Q:(2,2,2,R),
    R:(2,5,2259255519902268859),
    2259255519902268859:(2,3,17,540890369,40950191),
    540890369:(2,)*8+(29,41,1777),
    40950191:(2,5,43,95233),
}


@cache
def prime(q):
    if q not in CERT:
        return q>=2 and all(q%p for p in range(2,isqrt(q)+1))
    fs=CERT[q]
    assert prod(fs)==q-1 and all(prime(v) for v in set(fs))
    return any(pow(a,q-1,q)==1 and all(gcd(pow(a,(q-1)//v,q)-1,q)==1
                                        for v in set(fs)) for a in range(2,200))


def band(n,p):
    P=1
    while P*p<=n:P*=p
    return n//P,P


def char(x,r):
    z=pow(x%r,(r-1)//2,r)
    assert z in (1,r-1)
    return 1 if z==1 else -1


def hard_anchor():
    q=Q
    n=q*q
    D=1<<(n.bit_length()-1)
    assert prime(q) and prime(R) and q-1==8*R and q%48==41
    assert 3*D<2*n and 4*n<7*D
    assert 1016801==251*4051 and all(map(prime,(11,251,4051)))
    A=lcm(46,226)
    assert q%A==5
    for r, signs in [(47,(-1,1)),(227,(1,-1))]:
        assert prime(r) and r%60==47 and band(n,r)[0]==2
        a,b=(pow(2,q,r)+1)%r,(pow(2,n,r)+1)%r
        actual=(a*pow(3,-1,r)%r,b*pow(a,-1,r)%r)
        assert actual==(11%r,1016801%r) and tuple(char(v,r) for v in actual)==signs
    for p in [2,3,5,7]:
        b,_=band(n,p)
        assert p**(b-1)<q
    cover1={2:3,4:5,6:7,8:3,10:11}
    cover0={2:193,4:3,6:5,8:7,10:3}
    for signs,cover in [(1,cover1),(-1,cover0)]:
        for k,r in cover.items():
            v=k*n+signs
            assert prime(r) and 1<r<v and v%r==0
    print("actual q=17 mod 24 rank two, +/- gap to 10*n, min odd degree",R,flush=True)


def orientations():
    count=0
    for a,b,c,d in product(range(8),repeat=4):
        if c%4 or d%4:continue
        assert ((a-b+c-d)%4==2)==((b-a+c-d)%4==2)==((a-b)%4==2)
        if (a+b+c+d)%2==0:
            assert min(a+c,b+d)%2==min(b+c,a+d)%2==a%2==b%2
        count+=1
    print("exact direct/reflected mod-four and content controls",count,flush=True)


def actual_short_controls():
    # The complete digit gcd checks the branch eligibility before
    # norm weighting. This is not a census of large primes.
    count=order4=0
    for q in [17,41,89,113]:
        n=q*q
        for p in primerange(2,min(n,320)):
            if p==q:continue
            f=int(n_order(p,n))
            b,_=band(n,p)
            if f==4:order4+=1
            X=nmod_poly([0,1],p)
            H=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
            if H.degree():
                T=H.gcd(X.pow_mod(n,H)-1)
                if T.degree():
                    V=T//T.gcd(X.pow_mod(q,T)-1)
                    assert V.degree()%f==0
                    if V.degree():
                        assert b>=f+1 and int(n_order(p,q))==f
            count+=1
    print("actual short gcd controls",count,"with order-four eligible primes",order4,flush=True)


if __name__=="__main__":
    hard_anchor()
    orientations()
    actual_short_controls()
