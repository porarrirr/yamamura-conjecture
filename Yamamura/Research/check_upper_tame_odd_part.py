#!/usr/bin/env python3
"""Exact above-degree upper support exclusion for sparse q-1 odd parts."""
from collections import Counter
from math import gcd, isqrt, lcm
from argparse import ArgumentParser
from pathlib import Path
from functools import lru_cache
from sympy import Poly, cyclotomic_poly, factorint, isprime, symbols


@lru_cache(None)
def prime(n):
    """False uses a Fermat/strong probable-prime rejection or verified divisor.
    True additionally requires an exact recursive Lucas primality certificate.
    """
    if n < 2:
        return False
    if n <= 100000:
        return all(n%d for d in range(2,isqrt(n)+1))
    if not isprime(n):
        # Prove the rejection directly, instead of trusting the oracle.
        for a in range(2,100):
            if 1 < gcd(a,n) < n:
                return False
            if gcd(a,n)!=1:
                continue
            t,d=0,n-1
            while d%2==0:
                t,d=t+1,d//2
            x=pow(a,d,n)
            if x in (1,n-1):
                continue
            for _ in range(t-1):
                x=x*x%n
                if x==n-1:
                    break
            else:
                return False
        raise ArithmeticError(("unreplayed composite rejection",n))
    factors = {int(p):int(e) for p,e in factorint(n-1).items()}
    m=1
    for p,e in factors.items():
        assert prime(p)
        m *= p**e
    assert m==n-1
    for a in range(2,500):
        if pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in factors):
            return True
    raise ArithmeticError(("no Lucas witness below 500",n))


def oddpart(u):
    while u%2==0:
        u//=2
    return u


def band(n,p):
    x=p
    while x*p<=n:
        x*=p
    return n//x


def odd_roots(q):
    u=oddpart(q-1)
    ds=[p for p in range(2,u+1) if u%p==0 and prime(p)]
    g=next(g for a in range(1,q) for g in [pow(a,(q-1)//u,q)]
           if all(pow(g,u//p,q)!=1 for p in ds))
    for j in range(u):
        hj=u//gcd(u,j)
        a=pow(g,j,q)
        y=pow(a,q,q*q)
        assert y%q==a and pow(y,hj,q*q)==1
        yield hj,a,y


def power_shortlist(A,q,E):
    """Possible odd upper support away from q, for every n=A*q**E."""
    assert E>=1 and A>=1 and gcd(A,q)==1
    n=A*q**E
    for h,a,_ in odd_roots(q):
        for i in range(E):
            k=h*q**i
            m=q**(E-i)
            p_max=n//(k+1)
            if k+2>p_max:
                break
            y=pow(a,q**(E-i-1),m)
            assert 0<y<m and y%q==a and pow(y,h,m)==1
            for p in range(y,p_max+1,m):
                if p<k+2 or p%q==0 or band(n,p)<k+1:
                    continue
                if i and pow(p,h,m*q)==1:
                    continue  # strictly smaller q-depth
                yield p,k,"tame" if i==0 else "q-lift"


def shortlist(A,q):
    return power_shortlist(A,q,2)


def check_shortlist_formula():
    controls=0
    for A in (1,4,9,25):
        for q in (3,5,7,11,13,19,31,37):
            if gcd(A,q)!=1:
                continue
            for E in range(1,6):
                n=A*q**E
                if n>100000:
                    continue
                direct=set()
                modulus=q**E
                for p in range(2,n+1):
                    if p%q==0 or not prime(p):
                        continue
                    b=band(n,p)
                    # Test the order independently using powers of p, neither
                    # Teichmüller lifting nor any multiplicity shortcut.
                    v=p%modulus
                    for k in range(1,b):
                        if v==1:
                            if k%2:
                                direct.add((p,k))
                            break
                        v=v*p%modulus
                compressed={(p,k) for p,k,_ in power_shortlist(A,q,E) if prime(p)}
                assert compressed==direct, (A,q,E,compressed^direct)
                controls+=1
    print("direct order-shortlist controls",controls)


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def divide(a,b,p):
    a=trim(a[:])
    q=[0]*max(len(a)-len(b)+1,0)
    inv=pow(b[-1],-1,p)
    while len(a)>=len(b):
        d=len(a)-len(b)
        c=a[-1]*inv%p
        q[d]=c
        for j,z in enumerate(b):
            a[d+j]=(a[d+j]-c*z)%p
        trim(a)
    return q,a


def poly_gcd(a,b,p):
    while b:
        a,b=b,divide(a,b,p)[1]
    v=pow(a[-1],-1,p)
    return [z*v%p for z in a]


def mul_mod(a,b,f,p):
    c=[0]*max(0,len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return divide(c,f,p)[1]


def fast_product(a,b,p):
    if not a or not b:
        return []
    if min(len(a),len(b))<12:
        out=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]=(out[i+j]+x*y)%p
        return out
    size=(2*p.bit_length()+min(len(a),len(b)).bit_length()+7)//8
    x=int.from_bytes(b"".join(z.to_bytes(size,"little") for z in a),"little")
    y=int.from_bytes(b"".join(z.to_bytes(size,"little") for z in b),"little")
    z=(x*y).to_bytes(size*(len(a)+len(b)-1),"little")
    return [int.from_bytes(z[i:i+size],"little")%p for i in range(0,len(z),size)]


def reciprocal(f,p):
    size=len(f)
    rev=[z*pow(f[-1],-1,p)%p for z in f[::-1]]
    g=[1]
    while len(g)<size:
        j=min(2*len(g),size)
        h=fast_product(rev[:j],g,p)[:j]
        h=[(-z)%p for z in h]
        h[0]=(h[0]+2)%p
        g=fast_product(g,h,p)[:j]
    return g


def fast_rem(a,f,p,u):
    d=len(a)-len(f)+1
    if d<=0:
        return trim(a)
    inv=pow(f[-1],-1,p)
    q=fast_product(a[::-1][:d],[z*inv%p for z in u[:d]],p)[:d][::-1]
    r=fast_product(q,f,p)
    a=[(x-y)%p for x,y in zip(a,r)]
    assert all(x==0 for x in a[len(f)-1:])
    return trim(a)


def geom_gcd(f,e,p):
    r,x=[1],divide([0,1],f,p)[1]
    u=reciprocal(f,p) if len(f)>60 else None
    def mul(a,b):
        if u is None:
            return mul_mod(a,b,f,p)
        return fast_rem(fast_product(a,b,p),f,p,u)
    while e:
        if e%2:
            r=mul(r,x)
        x=mul(x,x)
        e//=2
    if not r:
        r=[0]
    r[0]=(r[0]-1)%p
    return poly_gcd(f,trim(r),p)


def harmonic_hit(q,p,b):
    f=[pow(i,-1,p) for i in range(1,b+1)]
    a=geom_gcd(f,q*q,p)
    c=geom_gcd(a,q,p) if len(a)>1 else [1]
    v,r=divide(a,c,p)
    assert not r
    return v


def probe(q,p):
    def series_at(a):
        return q%p if a==1 else (pow(a,q,p)-1)*pow(a-1,-1,p)%p
    a=p-2
    x=series_at(a)
    y=series_at(pow(a,q,p))
    def leg(t):
        return {0:0,1:1,p-1:-1}[pow(t,(p-1)//2,p)]
    return leg(x),leg(y)


def doubling_geom(a,k,p):
    """Independent geometric sum without division or special residue cases."""
    v,s=1,0
    for bit in bin(k)[2:]:
        s=s*(1+v)%p
        v=v*v%p
        if bit=="1":
            s=(s+v)%p
            v=v*a%p
    return v,s


def verify_probe(q,p,sign):
    v,z=doubling_geom(p-2,q,p)
    _,w=doubling_geom(v,q,p)
    assert v==pow(p-2,q,p)
    for value,sgn in zip((z,w),sign):
        assert pow(value,(p-1)//2,p)==sgn%p


def probe_pair(q):
    n=q*q
    rows={}
    tried=0
    # Deterministic short search around the middle of Band 2.
    for p in range((5*n//12)|1, n//2+1, 2):
        if not prime(p):
            continue
        assert band(n,p)==2
        tried+=1
        sign=probe(q,p)
        if 0 not in sign and sign != (1,1):
            rows.setdefault(sign,p)
        if len(rows)>=2 or tried==256:
            break
    return rows,tried


def small_exact_probes(q):
    assert q in (5,7)
    n=q*q
    x=symbols("x")
    L=lcm(*range(1,n+1))
    f=Poly.from_list([L//i for i in range(n,0,-1)]+[L],x,domain="ZZ")
    values=[int(Poly(cyclotomic_poly(d,x),x,domain="ZZ").resultant(f)) for d in (q,n)]
    assert all(a>0 for a in values) and gcd(values[1],L)==1
    rows={}
    for p in range(3,100,2):
        if not prime(p):
            continue
        sy=tuple({0:0,1:1,p-1:-1}[pow(a,(p-1)//2,p)] for a in values)
        if 0 not in sy and sy!=(1,1):
            rows.setdefault(sy,p)
        if len(rows)==2:
            break
    return rows


def emit_lean(rows,path):
    out=[]
    for row in rows:
        q,x,y,p=row
        out.append(f"({q},{p},{str(x==-1).lower()},{str(y==-1).lower()})")
    parts=[out[i:i+12] for i in range(0,len(out),12)]
    data=[]
    for i,batch in enumerate(parts):
        payload=",\n      ".join(batch)
        data.append(f"theorem band_two_replay_{i:02d} :\n"
                    f"    [ {payload} ].all checkProbe = true := by decide")
    path.write_text("\n\n".join(data)+"\n")


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=40)
    parser.add_argument("--emit-lean", type=Path)
    args=parser.parse_args()
    check_shortlist_formula()
    log, stats=[],Counter()
    lean_rows=[]
    probes=[]; exceptional=[]
    # Exercise the packed branch with exact quadratic remainders.
    for p in (101, 10007, 2305843009213693951):
        f=[(j*j+5*j+13)%p for j in range(103)]
        a=[(pow(17,j,p)+j)%p for j in range(197)]
        assert fast_rem(a,f,p,reciprocal(f,p))==divide(a,f,p)[1]
    max_b=0
    for u in range(1,512,2):
        for e in range(1,args.bits):
            q=1+u*2**e
            if q>=2**args.bits:
                break
            if not prime(q):
                continue
            n=q*q
            k=n.bit_length()-1
            if not 6*2**k<=4*n<7*2**k:
                continue
            stats['q3']+=1
            rows=list(shortlist(1,q))
            assert all(branch=="tame" for p,h,branch in rows)
            assert u!=3 or len(rows)<=1
            stats['candidates']+=len(rows)
            has_hit=False
            for p,h,branch in rows:
                if not prime(p):
                    continue
                stats['prime candidates']+=1
                b=band(n,p);max_b=max(b,max_b)
                if b>5000:
                    raise ArithmeticError(("very large harmonic band",q,p,h,b))
                v=harmonic_hit(q,p,b)
                log.append((q,u,p,h,b,len(v)-1))
                if len(v)>1:
                    stats['harmonic hits']+=1
                    has_hit=True
            if has_hit:
                exceptional.append(q)
            signs, tried=probe_pair(q)
            for (x,y),p in sorted(signs.items()):
                verify_probe(q,p,(x,y))
                lean_rows.append((q,x,y,p))
            if q in (5,7):
                signs=small_exact_probes(q)
                print("small exact",q,sorted(signs.items()))
            if len(signs)>=2:
                stats['rank2']+=1
            if any(x*y==-1 for x,y in signs):
                stats['full nonsquare']+=1
            if any(y==-1 for x,y in signs) and not has_hit:
                stats['upper odd above degree']+=1
            probes.append((q,u,sorted(signs.items()),tried,has_hit))
    print("Q3 counts",dict(stats),"maximum exact band",max_b,flush=True)
    print("kernel Band-2 records",len(lean_rows), "largest q",max(row[0] for row in probes))
    if args.emit_lean:
        emit_lean(lean_rows,args.emit_lean)
    print("possible upper exceptions",exceptional)
    for row in log:
        print("support",*row)
    for row in probes:
        print("probe",*row)


if __name__=="__main__":
    main()
