"""Batched quotient-ring harmonic resultant and exact even caps."""
from argparse import ArgumentParser
from functools import cache
from math import gcd,lcm,prod,isqrt
from time import monotonic

from flint import fmpz,fmpz_poly,fmpz_mod_poly_ctx
from sympy import factorint,mobius,primitive_root,cyclotomic_poly,isprime,Poly,Symbol

Z=Symbol("z")


def pair(n,d,a):
    def seg(lo,hi):
        if hi-lo==1:return a+d*lo,1
        m=(lo+hi)//2
        x,y=seg(lo,m)
        z,w=seg(m,hi)
        return x*z,y*z+x*w
    return seg(0,n//d)


def read_table(d,path):
    u=[]
    with open(path,"rb") as f:
        for _ in range(2*d):
            raw=f.read(4)
            assert len(raw)==4
            width=int.from_bytes(raw,"big",signed=True)
            assert width>0
            raw=f.read(width)
            assert len(raw)==width
            u.append(fmpz(int.from_bytes(raw,"big")))
        assert not f.read(1)
    return list(zip(u[0::2],u[1::2]))


def complete_fold(n,d,M,table=None):
    assert n%d==0
    if table is None:
        # Independent modular-only fold: replace E(a) by the common
        # D(Y)=product(Y+j) evaluated at a/d. Every division is a unit.
        C=fmpz_mod_poly_ctx(M)
        X=C.gen()
        fs=[X+j for j in range(n//d)]
        while len(fs)>1:
            fs=[fs[i]*fs[i+1] if i+1<len(fs) else fs[i] for i in range(0,len(fs),2)]
        D=fs[0]
        inv=pow(d,-1,M)
        z=[a*inv%M for a in range(1,d+1)]
        table=zip(map(int,D.multipoint_evaluate(z)),
                  (int(w)*inv%M for w in D.derivative().multipoint_evaluate(z)))
    Z=fmpz(M)
    t=[(int(fmpz(a)%Z),int(fmpz(b)%Z)) for a,b in table]
    assert len(t)==d
    pref=[1]
    for v,_ in t:
        pref.append(pref[-1]*v%M)
    inv=pow(pref[-1],-1,M)
    out=[0]*d
    for j in range(d-1,-1,-1):
        v,w=t[j]
        out[j]=inv*pref[j]*w%M
        inv=inv*v%M
    return fmpz_poly([1+out[-1]]+out[:-1])


@cache
def orbit_data(d):
    gens=[]
    for q,e in factorint(d).items():
        q=int(q)
        v=q**e; w=d//v
        gen=int(primitive_root(v))
        gens.append((1+w*(((gen-1)*pow(w,-1,v))%v),(q-1)*q**(e-1)))
    weights=[(j%d,int(mobius(d//j))) for j in range(1,d+1) if d%j==0]
    return gens,weights


def norm_fold(d,M,P):
    assert d>1 and d%2
    Z=fmpz(M)
    gens,weights=orbit_data(d)
    def mul(a,b):
        c=a*b
        return fmpz_poly([(c[i]+c[i+d])%Z for i in range(d)])
    for g,t in gens:
        def shift(a,j):
            u=pow(g,-j,d)
            return fmpz_poly([a[i*u%d] for i in range(d)])
        def product(k):
            if k==1:
                return P
            a=product(k//2)
            z=mul(a,shift(a,k//2))
            return mul(z,shift(P,k-1)) if k%2 else z
        P=product(t)
    assert all(P[j]==P[gcd(j,d)%d] for j in range(d))
    return int(sum(P[j]*w for j,w in weights)%Z)


def exact_controls():
    Z=Symbol("z")
    for n,d,pp in ((15,3,(17,19)),(45,15,(47,53)),(45,45,(47,53)),(81,9,(83,89)),(225,45,(227,233))):
        M=prod(p*p for p in pp)
        T=[pair(n,d,a) for a in range(1,d+1)]
        P=complete_fold(n,d,M,T)
        assert P==complete_fold(n,d,M)
        L=lcm(*range(1,n+1))
        A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
        G=fmpz_poly([int(c) for c in reversed(Poly(cyclotomic_poly(d,Z),Z).all_coeffs())])
        exp=int(G.resultant(A)) * pow(L,-G.degree(),M)%M
        assert norm_fold(d,M,P)==exp
    q=227;n=q*q;p=108961
    P=(p,110323)
    P=tuple(x for x in P if isprime(x) and x%n!=1 and x%q==1)
    assert p in P
    M=prod(x*x for x in P)
    g=gcd(M,norm_fold(q,M,complete_fold(n,q,M)))
    assert g%p==0 and g%(p*p)!=0 and isqrt(g)**2!=g
    print("five lower/mixed unnormalized norm checks and a private exact odd-cap witness",flush=True)


def nonlifted(q,p):
    f=q-1
    for t in factorint(f):
        t=int(t)
        while f%t==0 and pow(p,f//t,q)==1:
            f//=t
    assert pow(p,f,q)==1
    return pow(p,f,q*q)!=1


def certify_batch(q,ps,table):
    assert isprime(q) and all(p>q*q and isprime(p) and nonlifted(q,p) for p in ps)
    assert len(set(ps))==len(ps)
    M=prod(p*p for p in ps)
    P=complete_fold(q*q,q,M,table)
    g=gcd(M,norm_fold(q,M,P))
    result=[(p,1 if g%(p*p) else 2) for p in ps if g%p==0]
    assert (isqrt(g)**2!=g)==any(v==1 for p,v in result)
    return result


def split_scan(q,start,count,size,table):
    assert table is not None and count>0 and size>0 and start%2==0
    t=monotonic()
    ps=[];tested=0
    for k in range(start,10**10,2):
        p=k*q+1
        if p<=q*q or k%q==0 or not isprime(p):
            continue
        ps.append(p)
        if len(ps) < min(size,count-tested):
            continue
        M=prod(ps)
        f=complete_fold(q*q,q,M,table)
        v=norm_fold(q,M,f)
        c=gcd(M,v)
        hits=[p for p in ps if c%p==0]
        tested+=len(ps)
        print(tested,ps[0],ps[-1],k,hits,round(monotonic()-t,2),flush=True)
        if hits:
            report=certify_batch(q,hits,table)
            print("capped actual valuations",report,flush=True)
            if any(k==1 for _,k in report):
                return
        ps=[]
        if tested==count:return


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument('--q',type=int)
    cli.add_argument('--primes',type=int,nargs='+')
    cli.add_argument('--table')
    cli.add_argument('--scan-start',type=int)
    cli.add_argument('--scan-count',type=int,default=64)
    cli.add_argument('--batch-size',type=int,default=64)
    a=cli.parse_args()
    exact_controls()
    if a.q:
        T=read_table(a.q,a.table) if a.table else None
        if a.scan_start is not None:
            split_scan(a.q,a.scan_start,a.scan_count,a.batch_size,T)
        else:
            assert a.primes
            print("capped lower norms",certify_batch(a.q,a.primes,T),flush=True)
