#!/usr/bin/env python3
"""Exact joint signs, cyclotomic identities, and independent actual folds."""
from collections import Counter
from math import isqrt, prod
from sympy import Matrix, Poly, Symbol, cyclotomic_poly, divisors, factorint, isprime, primerange

X = Symbol("X")
PATTERNS = [1, 9, 25, 49, 81, 121, 225]


def leg(x, p):
    return 0 if x%p==0 else (1 if pow(x,(p-1)//2,p)==1 else -1)


def geo(a, n, p):
    return (pow(a,n,p)-1)*pow(a-1,-1,p)%p


def signatures(q, A, p):
    a=(-2)%p
    b=pow(a,A,p)
    return leg(geo(a,A,p),p), leg(geo(b,q,p),p), leg(geo(pow(b,q,p),q,p),p)


def packet_polys(A, q):
    g0=Poly.from_list([1]*A,X)
    g1=Poly(sum(X**(A*i) for i in range(q)),X)
    g2=Poly(sum(X**(A*q*i) for i in range(q)),X)
    return g0,g1,g2


def folded(n, m, p, w):
    coefs=[0]*m
    coefs[0]=w%p
    for i in range(1,n+1):
        j,d=i,1
        while j%p==0:
            j//=p
            d*=p
        coefs[i%m]=(coefs[i%m]+w//d*pow(j,-1,p))%p
    return Poly.from_list(coefs[::-1],X,modulus=p)


def true_packet_chars(A, q, p, require_band=True):
    n=A*q*q
    w=1
    while p*w<=n:
        w*=p
    if require_band:
        assert w>1 and 2*w<=n<3*w
    polys=packet_polys(A,q)
    out=[]
    for k,f in enumerate(polys):
        m=A if k==0 else A*q**k
        eff=folded(n,m,p,w)
        r=int(f.set_modulus(p).resultant(eff))%p
        out.append(leg(r,p))
    return tuple(out)


def square_root_cutoff_anchor():
    # The same reduced class gives both signatures on recurrent whole Q3 blocks.
    q,A,k=1709,9,24
    n=A*q*q
    assert isprime(q) and (q%29,q%113)==(27,14)
    assert 6*2**k <= 4*n < 7*2**k
    for p,l,e,sgn in [(59,29,4,(1,-1,1)),(227,113,3,(1,1,-1))]:
        assert isprime(p) and p%4==3 and pow(-2,l,p)==1
        assert 4*p**e < 3*2**k and 7*2**k < 12*p**e
        assert signatures(q,A,p)==sgn
    p0=8762051
    assert isprime(p0) and 2*p0<=n<3*p0 and p0*p0>n
    assert signatures(q,A,p0)==(-1,-1,1)

    g=Poly(sum(X**i for i in range(A)),X)
    ds=divisors(q-1)
    orders={a:next(d for d in ds if pow(a,d,q)==1) for a in range(1,q)}
    count=0
    base_nonunits=[]
    for p in primerange(2,isqrt(n)+1):
        e,w=0,1
        while w*p<=n:
            e,w=e+1,w*p
        b=n//w
        if p==q:
            K=Poly.from_list([pow(u,-1,p) for u in range(b,0,-1)],X,modulus=p)
            assert K.gcd(Poly(X**A-1,X,modulus=p)).degree()==0
        elif orders[p%q]%2 and orders[p%q]<=b-1:
            K=Poly.from_list([pow(u,-1,p) for u in range(b,0,-1)],X,modulus=p)
            one=Poly(1,X,modulus=p)
            for j in [1,2]:
                d=orders[p%q]
                if j==2 and pow(p,d,q*q)!=1:
                    d*=q
                if d>b-1:
                    continue
                # Binary geometric sum computes Phi_(q^j)(X^A) modulo K.
                z=Poly(X**(A*q**(j-1)),X,modulus=p)%K
                v,r,h,i=one,one,0*one,q
                while i:
                    if i&1:
                        h,r=(h+r*v)%K,r*z%K
                    v,z=(v+z*v)%K,z*z%K
                    i//=2
                assert K.gcd(h).degree()==0
                count+=1
        for t in range(1,5):
            m=p**t
            co=[0]*A
            co[0]=w%m
            for k in range(min(t,e+1)):
                d,inc=p**(e-k),p**k
                for u in range(1,n//d+1):
                    if u%p:
                        co[d*u%A]=(co[d*u%A]+inc*pow(u,-1,m))%m
            H=Poly.from_list(co[::-1],X)
            v=int(g.resultant(H))%m
            if p in (19,59,227):
                cols=[(Poly(X**j,X)*H)%g for j in range(A-1)]
                M=Matrix([[col.nth(i) for col in cols] for i in range(A-1)])
                assert int(M.det())%m==v
            if v:
                if t>1:
                    base_nonunits.append((p,t-1,v))
                assert (t-1)%2==0
                break
        else:
            raise AssertionError((p,"unresolved base precision"))
    assert count==3 and base_nonunits==[(19,2,2166)]
    return n,isqrt(n),count,base_nonunits


def main():
    cnt=0
    for l in primerange(5,80):
        if l%4!=1:
            continue
        fs=factorint((2**l+1)//3)
        assert prod(p**e for p,e in fs.items())==(2**l+1)//3
        p=min(p for p,e in fs.items() if e%2 and p%4==3)
        a=(-2)%p
        assert a!=1 and pow(a,l,p)==1
        i=next(j for j in range(1,l) if j*j%l==l-1)
        for A in PATTERNS:
            if A%l==0:
                continue
            sig=Counter()
            for q in range(1,l):
                s,u,v=signatures(q,A,p)
                assert signatures(l-q,A,p)==(s,-u,-v)
                assert prod(signatures(i*q%l,A,p)[1:])==-u*v
                sig[u,v]+=1
                cnt+=1
            assert set(sig.values())=={(l-1)//4} and len(sig)==4

    factors=0
    for A in [1,9,25,49,81]:
        for q in [3,5,7,11,13]:
            if A%q==0:
                continue
            for j,packet in enumerate(packet_polys(A,q)[1:],1):
                expected=prod((cyclotomic_poly(d*q**j,X,polys=True) for d in divisors(A)), start=Poly(1,X))
                assert packet==expected
                factors+=1

    cases=[(1,17,11),(1,19,11),(9,19,11),(81,7,11)]
    for A,q,p in cases:
        assert true_packet_chars(A,q,p)==signatures(q,A,p)

    # Actual q²-degree packets can have rank two even though some other
    # probes have a zero, a positive product, or both.
    rank=[]
    for q in [5,7,11,13]:
        observed=set()
        for p in primerange(3,137):
            _,a,b=true_packet_chars(1,q,p,require_band=False)
            if a and b:
                observed.add((a,b))
        assert len(observed-{(1,1)})>=2
        rank.append((q,sorted(observed)))
    rank3=[]
    for A,q in [(9,5),(25,3),(9,7)]:
        rows={}
        for p in primerange(3,61):
            vals=true_packet_chars(A,q,p,require_band=False)
            if all(vals):
                rows.setdefault(vals,p)
        assert all(any(prod(row[i] for i in range(3) if (m>>i)&1)==-1
                       for row in rows) for m in range(1,8))
        rank3.append((A,q,rows))
    print(f"{cnt} joint pairings, {factors} conductor identities, {3*len(cases)} direct packet folds, {len(rank)} actual rank-two examples, {len(rank3)} rank-three examples")
    print(rank)
    print(rank3)
    print("square-root cutoff:",square_root_cutoff_anchor())


if __name__=="__main__":
    main()
