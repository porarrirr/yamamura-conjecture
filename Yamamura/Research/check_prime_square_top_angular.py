"""Exact actual prime-square opposite-label search and independent DFT replay."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from flint import nmod_poly
from sympy import isprime, primerange, sqrt_mod, factorint


def strict(n):
    M=1<<(n.bit_length()-1)
    return 6*M<=4*n<7*M


def coeffs(n, mod):
    out=[1,1]
    for i in range(2,n+1):
        out.append((-(mod//i)*out[mod%i])%mod)
    return out


def primitive(q,p):
    n=q*q
    es=[n//l for l in factorint(n)]
    for a in range(2,p):
        r=pow(a,(p-1)//n,p)
        if all(pow(r,e,p)!=1 for e in es):
            return r
    raise AssertionError("missing primitive root")


def label(x,q,p,z):
    base=pow(z,q,p)
    want=pow(x,q,p)
    w=1
    for i in range(q):
        if w==want:
            return 0 if i==0 else (1 if pow(i,(q-1)//2,q)==1 else -1)
        w=w*base%p
    raise AssertionError("not an nth root")


def mark(a,p):
    x=pow(a,(p-1)//2,p)
    assert x in (1,p-1)
    return 1 if x==1 else -1


def horner(c,x,mod):
    s=0
    for a in reversed(c):
        s=(s*x+a)%mod
    return s


def dig(liftcoeff,x,n,p):
    M=p*p
    # Hensel correction by one Newton step for X^n−1.
    d=((pow(x,n,M)-1)//p)%p
    y=(x-p*d*pow(n*pow(x,n-1,p),-1,p))%M
    assert pow(y,n,M)==1 and y%p==x
    v=horner(liftcoeff,y,M)
    assert v%p==0
    return v//p


def row(pair, complete=False):
    q,k=pair
    n=q*q
    p=k*n+1
    cs=coeffs(n,p)
    f=nmod_poly(cs,p)
    crit=nmod_poly([1]*n,p)
    g=f.gcd(crit)
    if g.degree()!=2:
        return (q,k,p,g.degree())
    m=int(g[1])
    roots=sorted((-m+d)*pow(2,-1,p)%p for d in sqrt_mod(m*m-4*int(g[0]),p,all_roots=True))
    z=primitive(q,p)
    labels=[label(x,q,p,z) for x in roots]
    if sorted(labels)!=[-1,1]:
        return (q,k,p,g.degree(),roots,labels)
    lc=coeffs(n,p*p)
    digits=[dig(lc,x,n,p) for x in roots]
    remain=int((crit//g).resultant(f))
    unit=remain*digits[0]*digits[1]%p
    sign=mark(unit,p) if unit else 0
    if complete:
        assert all(pow(x,n,p)==1 and horner(cs,x,p)==0 for x in roots)
        indep=chirp(q,p,z,cs)
        assert indep==(roots,remain)
    return (q,k,p,g.degree(),roots,labels,digits,remain,unit,sign)


def chirp(q,p,z,cs):
    n=q*q
    # Triangular exponent T(j)=j(j−1)/2 has
    # T(i)+T(j+1)−T(i−j) = i*j. Fold a circular correlation at n.
    pos,neg=[],[]
    w,r=1,1
    for i in range(n):
        pos.append(w)
        w,r=w*r%p,r*z%p
    zi=pow(z,-1,p)
    w,r=1,1
    for i in range(n):
        neg.append(w)
        w,r=w*r%p,r*zi%p
    a=[(cs[0]+cs[-1])%p]+cs[1:-1]
    A=nmod_poly([a[j]*pos[(j+1)%n]%p for j in range(n)],p)
    B=nmod_poly(neg,p)
    C=A*B
    remaining=1
    roots=[]
    x=1
    for i in range(1,n):
        x=x*z%p
        v=((int(C[i])+int(C[i+n]) if i+n<=C.degree() else int(C[i]))*pos[i])%p
        if i<12:
            assert v==horner(cs,x,p)
        if v==0:
            roots.append(x)
        else:
            remaining=remaining*v%p
    return sorted(roots),remaining


def scan(limit,workers,ks):
    candidates=[(int(q),k) for q in primerange(5,limit+1)
                if q%4==3 and strict(q*q)
                for k in ks if isprime(k*q*q+1)]
    triple = sum(k%24==18 for q,k in candidates)
    same_family = sum(q%24==23 and k%24==18 for q,k in candidates)
    print("eligible",len(candidates),"triple-mark",triple,"of which q = 23 mod 24",same_family,flush=True)
    totals={}
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for i,out in enumerate(pool.map(row,candidates,chunksize=1),1):
            totals[out[3]]=totals.get(out[3],0)+1
            if out[3]>=2 or i%20==0:
                print(i,out,flush=True)
    print("scan complete",len(candidates),totals,flush=True)



def anchors():
    for q,k,x,want in [(79,22,66228,122963),(167,10,157808,45711)]:
        n=q*q
        p=k*n+1
        assert strict(n) and isprime(p)
        cs=coeffs(n,p)
        f=nmod_poly(cs,p)
        crit=nmod_poly([1]*n,p)
        g=nmod_poly([(-x)%p,1],p)
        assert f.gcd(crit)==g
        z=primitive(q,p)
        assert label(x,q,p,z) in (-1,1)
        roots,reg=chirp(q,p,z,cs)
        assert roots==[x] and reg==int((crit//g).resultant(f))
        assert dig(coeffs(n,p*p),x,n,p)==want
        assert reg*want%p != 0
        print("known singleton replay",q,k,p,x,want,reg,flush=True)


    # Known mixed-square two-root control #467. It is NOT a prime-square hit.
    s,p=327,213859
    n=s*s
    cs=coeffs(n,p)
    f=nmod_poly(cs,p)
    crit=nmod_poly([1]*n,p)
    g=f.gcd(crit)
    assert g.degree()==2
    roots,regular=chirp(s,p,primitive(s,p),cs)
    assert len(roots)==2 and all(pow(x,35643,p)==1 for x in roots)
    assert regular==int((crit//g).resultant(f))
    lc=coeffs(n,p*p)
    ds=[dig(lc,x,n,p) for x in roots]
    assert all(ds) and regular*ds[0]*ds[1]%p==174388 and mark(174388,p)==-1
    print("known mixed two-root replay",p,roots,ds,regular,flush=True)


if __name__=="__main__":
    arg=ArgumentParser()
    arg.add_argument("--limit",type=int,default=1100)
    arg.add_argument("--workers",type=int,default=2)
    arg.add_argument("--strides",type=int,nargs="+",default=[6,10,18,22,30,34,42,46,54,58,66,70,78,82])
    arg.add_argument("--pair",type=int,nargs=2)
    arg.add_argument("--anchors",action="store_true")
    a=arg.parse_args()
    if a.anchors:
        anchors()
    elif a.pair:
        print(row(tuple(a.pair),True))
    else:
        scan(a.limit,a.workers,a.strides)
