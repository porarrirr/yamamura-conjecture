#!/usr/bin/env python3
"""Exact controls for the disjoint Gaussian detector argument (stdlib only)."""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod
from random import Random


def primes_upto(n):
    sieve=bytearray(b"\x01")*(n+1)
    sieve[:2]=b"\x00\x00"
    for q in range(2,isqrt(n)+1):
        if sieve[q]:
            sieve[q*q::q]=b"\x00"*((n-q*q)//q+1)
    return [i for i in range(n+1) if sieve[i]]


# Enough for the finite window choices; the mathematical theorem is not bounded.
PR=primes_upto(900_000)


def fac(m):
    out={}
    for d in PR:
        if d*d>m:
            break
        while m%d==0:
            out[d]=out.get(d,0)+1
            m//=d
    if m>1:
        out[m]=out.get(m,0)+1
    return out


def root_floor(n,e):
    l,h=0,1<<((n.bit_length()+e-1)//e)
    while l<h:
        m=(l+h+1)//2
        if m**e<=n:
            l=m
        else:
            h=m-1
    return l


def chi(t,p):
    v=pow(t%p,(p-1)//2,p)
    assert v in (0,1,p-1)
    return -1 if v==p-1 else v


def geom(s,p):
    return (pow(-2,s*s,p)-1)*pow(-3,-1,p)%p


def period(p,r,fs):
    m=r
    for q in fs:
        while m%q==0 and pow(-2,m//q,p)==1:
            m//=q
    assert pow(-2,m,p)==1
    assert all(pow(-2,m//q,p)!=1 for q in fac(m))
    return m


def pool(x,K,U):
    y=root_floor(x**10,11)
    assert x+y<PR[-1]
    start=bisect_right(PR,x)
    end=bisect_right(PR,x+y)
    out=[]
    for p in PR[start:end]:
        if p%8!=3 or p%K!=(-1)%K or gcd((p-1)//2,U)!=1:
            continue
        r=(p-1)//2
        f=fac(r)
        if all(q%4==1 for q in f):
            M=period(p,r,f)
            if M>1:
                out.append((p,r,M,f))
    return y,out


def select(P,k):
    out=[]
    for p,r,m,fs in sorted(P,key=lambda z:z[2]):
        if all(gcd(r,a[1])==1 for a in out):
            out.append((p,r,m,fs))
            if len(out)==k:
                break
    return out


def edge_controls(P,y,L):
    # Count pairs with common p-1 factors, and compare to a separate
    # sum over congruence multiplicities. Edge sum may overcount.
    multiplicity={}
    for _,_,_,fs in P:
        for q in fs:
            multiplicity[q]=multiplicity.get(q,0)+1
    pairs=sum(gcd(a[1],b[1])>1 for a,b in combinations(P,2))
    sums=sum(comb(n,2) for n in multiplicity.values())
    assert pairs<=sums
    large=0
    for q,n in multiplicity.items():
        if q>L:
            d=comb(n,2)
            assert n<=y//q+1
            if d:
                assert q<=y and d*q*q<=y*y
                large+=d
    assert L*large<=y*y  # sum_{d>L} d^(-2) <= integral
    return pairs


def f(q):
    return F(q-1,q-2)


def euler_controls():
    checks=0
    for K,U,q in [(3,5,13),(21,65,17),(15,17,29),(11,5*13*17,29),
                  (3*7*13,5*17*29,37),(7*11*19,13*29*41,53)]:
        assert gcd(K,U)==gcd(q,K*U)==1
        uf=fac(U)
        assert all(t%4==1 for t in uf)
        assert all(1+f(t)/(t-1)==f(t) for t in uf)
        main=F(prod(t-2 for t in uf),U*q)*prod(F(t,t-1) for t in uf)*F(q,q-1)
        assert main==prod(1/f(t) for t in uf)/(q-1)
        # Additional fixed class p=-1 yields all requested odd
        # primes as quadratic residues at p=3 mod 8.
        ps=0
        for p in PR[:2500]:
            if p%8==3 and p%K==K-1:
                assert all(chi(t,p)==1 for t in fac(K))
                outsider=next(q for q in PR[1:] if q!=p and chi(q,p)==-1)
                assert outsider not in fac(K)
                assert chi(outsider*prod(t**3 for t in fac(K)),p)==-1
                ps+=1
        assert ps
        checks+=ps
    return checks


def selberg_controls():
    count=0
    for Q in (1,3,5,7,13,15,35,65,3*5*13):
        for z in (10,23,41,60):
            D={}
            for j in range(1,z+1,2):
                fs=fac(j)
                if all(v==1 for v in fs.values()) and gcd(j,Q)==1:
                    D[j]=fs
            g=lambda j: prod((F(1+(q%4==3),q) for q in fac(j)),start=F(1))
            def hh(j):
                return prod((g(q)/(1-g(q)) for q in D[j]),start=F(1))
            G=sum((hh(j) for j in D),F(0))
            lam={}
            for j,fs in D.items():
                s=sum((hh(k) for k in D if j*k<=z and gcd(j,k)==1),F(0))
                lam[j]=(-1)**len(fs)*hh(j)/g(j)*s/G
                assert abs(lam[j])<=j
            assert lam[1]==1
            exact=sum((lam[a]*lam[b]*g(lcm(a,b)) for a,b in product(D,repeat=2)),F(0))
            diagonal=sum(
                (sum((lam[j]*g(j) for j in D if j%l==0),F(0))**2/hh(l)
                 for l in D),F(0))
            assert exact==diagonal==1/G
            # An actual progression: exact Selberg-square upper bound.
            allowed=[q for q in PR if q<=z and q>2 and gcd(q,Q)==1]
            scale=93
            def count_hit(t,d):
                return all(t%q==0 or (q%4==3 and t%q==1) for q in D[d])
            alive=0
            sq=F(0)
            for i in range(scale):
                t=10_003+i*8*Q
                alive+=not any(t%q==0 or (q%4==3 and t%q==1) for q in allowed)
                sq+=sum((lam[d] for d in D if count_hit(t,d)),F(0))**2
            assert alive<=sq<=scale*exact+z**6
            count+=1
    return count


def packet_signs(p,m):
    # Code rows of (A, J) as a binary vector.  A zero evaluation
    # is treated as unavailable, not as a negative sign.
    D=prod(q**((e+1)//2) for q,e in fac(m).items())
    out=[]
    for s in range(m):
        total=chi(geom(s,p),p)
        if not total:
            assert s%D==0
            out.append(0)
            continue
        lower=chi((pow(-2,s,p)-1)*pow(-3,-1,p),p)
        assert lower and s%D
        out.append(int(lower==-1)+2*int(total==-1))
    c=(m-m//D)//4
    assert all(out.count(x)==c for x in (1,2,3))
    return out


def rank_two(vs):
    return len({v for v in vs if v})>=2


def finite_rank_formula():
    for r in range(1,8):
        want=(2**r-1)*(2**r-2)
        assert sum(rank_two(row) for row in product(range(4),repeat=r))==want

def crt_controls():
    cases=full=totaledges=rankcases=0
    finite_rank_formula()
    rng=Random(128)
    for K,U in [(1,1),(3,5),(5,13),(7,5*13),(21,5*13),(3,5*13*17)]:
        if gcd(K,U)>1:
            continue
        for x in (181,300,713,1500,3000,11_000,60_000,200_000):
            y,P=pool(x,K,U)
            totaledges+=edge_controls(P,y,7)
            A=select(P,3)
            if len(A)<2:
                continue
            orders=[m for _,_,m,_ in A]
            assert all(gcd(a,b)==1 for a,b in combinations(orders,2))
            assert all(gcd(m,K)==1 for m in orders)
            signs=[[chi(geom(s,p),p) for s in range(m)] for p,_,m,_ in A]
            bound=prod(sum(x!=-1 for x in row) for row in signs)
            M=prod(orders)
            for _ in range(60):
                residues=[rng.randrange(m) for m in orders]
                r=sum(s*(M//m)*pow((M//m)%m,-1,m)
                      for s,m in zip(residues,orders))%M
                assert all(r%m==s for s,m in zip(residues,orders))
                assert all(chi(geom(r,p),p)==row[s]
                           for (p,_,_,_),row,s in zip(A,signs,residues))
            if M<=300_000:
                count=sum(all(row[(K*(2*i+1))%m]!=-1 for row,m in zip(signs,orders))
                          for i in range(M))
                assert count==bound
                vec=[packet_signs(p,m) for p,_,m,_ in A]
                bad=(sum(prod(row.count(0)+row.count(v) for row in vec)
                         for v in (1,2,3))-2*prod(row.count(0) for row in vec))
                exact=sum(rank_two([row[(K*(2*i+1))%m] for row,m in zip(vec,orders)])
                          for i in range(M))
                assert exact==M-bad and exact>0
                rankcases+=1
                full+=1
            cases+=1
    assert cases>=12 and full>=2 and totaledges
    return cases,full,totaledges,rankcases


def resultant_mod(a,b,p):
    # Euclidean full-polynomial resultant, not the geometric closed form.
    scale=1
    while b:
        m,n=len(a)-1,len(b)-1
        if n==0:
            return scale*pow(b[0],m,p)%p
        if (m*n)&1:
            scale=-scale
        r=a[:]
        inv=pow(b[-1],-1,p)
        support=[(j,c) for j,c in enumerate(b) if c]
        while len(r)>=len(b):
            t=r[-1]*inv%p
            k=len(r)-len(b)
            for j,c in support:
                r[k+j]=(r[k+j]-t*c)%p
            while r and not r[-1]:
                r.pop()
        if not r:
            return 0
        scale=scale*pow(b[-1],m-len(r)+1,p)%p
        a,b=b,r
    return 0


def actual_outside_controls():
    cases=[(57,1259,105,True),(167,13859,1155,True),
           (159,8819,105,False),(159,10499,105,False)]
    packet=[]
    for s,p,K,force_total in cases:
        n=s*s
        X=1<<(n.bit_length()-1)
        assert 6*X<4*n<7*X and 2*p<=n<3*p
        assert p%K==K-1 and p%8==3
        assert p in PR and all(q%4==1 for q in fac((p-1)//2))
        v=[0]*(n+1)
        for i in range(1,n+1):
            if i%p==0:
                v[i]=pow(i//p,-1,p)
        while not v[-1]:
            v.pop()
        b=resultant_mod([1]*n,v,p)
        lower=resultant_mod([1]*s,v,p)
        upper=resultant_mod([int(i%s==0) for i in range(n-s+1)],v,p)
        assert lower and upper and b == lower*upper%p
        assert chi(lower,p)==chi((pow(-2,s,p)-1)*pow(-3,-1,p),p)
        assert chi(b,p)==chi(geom(s,p),p)
        if force_total:
            assert chi(b,p)==-1
        else:
            packet.append(int(chi(lower,p)==-1)+2*int(chi(b,p)==-1))
        assert all(chi(q,p)==1 for q in fac(K))
    assert rank_two(packet) and 159==3*53 and any(v&2 for v in packet)
    return len(cases)

def main():
    selberg=selberg_controls()
    escape=euler_controls()
    cases,full,edges,rankcases=crt_controls()
    actual=actual_outside_controls()
    print(f"{selberg} exact Selberg forms; {escape} finite-support reciprocity controls")
    print(f"{actual} independent full-resultant controls with an excluded prime set")
    print(f"{cases} disjoint selection/CRT windows, {full} full cycles; "
          f"{edges} exact conflicting pairs in the tested pools; "
          f"{rankcases} exact rank-two product cycles")


if __name__=="__main__":
    main()
