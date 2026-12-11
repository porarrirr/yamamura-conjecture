"""Exact high-order unit CRT witnesses for actual nested cyclotomic packets."""
from argparse import ArgumentParser
from math import isqrt, prod
from flint import fmpz_mod_poly_ctx
from sympy import primerange


def seg_primes(lo,hi):
    flags=bytearray(b"\1")*(hi-lo+1)
    for p in primerange(2,isqrt(hi)+1):
        j=max(p*p,lo+(-lo)%p)
        if j<=hi:
            flags[j-lo:hi-lo+1:p]=b"\0"*(((hi-j)//p)+1)
    return flags


def pocket(N,e,t,cap):
    def nth(n):
        lo,hi=0,1<<((n.bit_length()+e-1)//e)
        while hi-lo>1:
            m=(lo+hi)//2
            if m**e<=n:
                lo=m
            else:
                hi=m
        return lo
    lo,hi=nth(3*N//5),nth(7*N//10)
    step=1<<(t+1)
    out=[]
    for start in range(lo,hi+1,1000000):
        end=min(hi,start+999999)
        ptab=seg_primes(start,end)
        dtab=seg_primes((start-1)//2,(end-1)//2)
        for p in range(start+(3-start)%step,end+1,step):
            if ptab[p-start] and dtab[(p-1)//2-(start-1)//2] and 5*p**e>=3*N and 10*p**e<=7*N:
                out.append((p,(p-1)//2,e))
                if len(out)==cap:
                    return out
    return out


def sym(a,p):
    z=pow(a%p,(p-1)//2,p)
    assert z in (0,1,p-1)
    return int(z==p-1)


def row(s,p,d,t):
    assert s%d
    out=0
    q=s%d
    for j in range(t):
        z=(pow(-2,q,p)-1)*pow(-3,-1,p)%p
        assert z
        out|=sym(z,p)<<j
        q=q*q%d
    return out


def alternate(s,p,t):
    C=fmpz_mod_poly_ctx(p)
    x=C.gen()
    H=x+x*x*pow(2,-1,p)
    out=0
    m=s
    for j in range(t):
        V=(x.pow_mod(m,H*(x-1))-1)//(x-1)
        unit=pow(2,1-m,p)*int(H.monic().resultant(V))%p
        assert unit
        out|=sym(unit,p)<<j
        m*=m
    return out


def rank(rows):
    B={}
    for w in rows:
        while w:
            j=w.bit_length()-1
            if j in B:
                w^=B[j]
            else:
                B[j]=w
                break
    return len(B)


def prove_pair_primes(probes,t):
    ps=[p for p,d,e in probes]
    ds=[d for p,d,e in probes]
    assert len(set(ps+ds))==2*len(ps)
    small=list(primerange(2,isqrt(max(ps))+1))
    for p,d,e in probes:
        assert p==2*d+1 and d%(1<<t)==1 and p%8==3
        assert all(p%a for a in small if a*a<=p)
        assert all(d%a for a in small if a*a<=d)
        assert pow(-2,d,p)==1 and (-2)%p!=1


def root_exact(d,t):
    for g in range(2,100):
        z=pow(g,(d-1)//(1<<t),d)
        if pow(z,1<<(t-1),d)==d-1:
            return z
    raise ValueError(d)


def orbit_controls(probes,t):
    for p,d,e in probes:
        z=root_exact(d,t)
        for s in (2,3,7,13,29):
            assert {row(s*pow(z,k,d)%d,p,d,t) for k in range(1<<t)}==set(range(1<<t))


def search(t=8):
    for s in primerange(5,60):
        n=s**(1<<(t-1)); k=n.bit_length()-1
        N=1<<k
        if not 6*N<=4*n<7*N:
            continue
        probes=[]
        for e in range(1,k+1):
            P=N.bit_length()/e
            if not 25<=P<=34:
                continue
            probes+=pocket(N,e,t,64)
            dedup={}
            for p,d,f in probes:
                dedup[p]=(p,d,f)
            probes=list(dedup.values())
            if len(probes)>=64:
                break
        if len(probes)>=64:
            probes=probes[:64]
            v=[row(s,p,d,t) for p,d,e in probes]
            print("anchor",s,k,t,probes,"rows",v,"rank",rank(v),flush=True)
            yield s,k,probes


def cols(rr,t):
    return [sum(((r>>j)&1)<<i for i,r in enumerate(rr)) for j in range(t)]


def annihilators(forbidden,columns):
    basis={}
    for v,tag in [(w,0) for w in forbidden]+[(w,1<<i) for i,w in enumerate(columns)]:
        while v:
            j=v.bit_length()-1
            if j in basis:
                w,g=basis[j]
                v^=w; tag^=g
            else:
                basis[j]=(v,tag)
                break
        else:
            assert tag==0
    out=[]
    for i in range(len(columns)):
        z=0
        for j,(v,g) in sorted(basis.items()):
            if ((v&z).bit_count() ^ (g>>i))&1:
                z|=1<<j
        assert all((u&z).bit_count()%2==0 for u in forbidden)
        assert [(u&z).bit_count()%2 for u in columns]==[int(j==i) for j in range(len(columns))]
        out.append(z)
    return out


def fixed_anchors():
    t=8
    for q,K,e,R,Y in [(19,543,16,512,3617),(11,442,14,256,680)]:
        n=q**(1<<(t-1))
        N=1<<K
        assert 6*N<=4*n<7*N
        ps=pocket(N,e,t,R)
        assert len(ps)==R and all(3*N<=5*p**e and 10*p**e<=7*N and n//p**e==2
                                  for p,d,e in ps)
        prove_pair_primes(ps,t)
        rr=[row(q,p,d,t) for p,d,e in ps]
        assert rr==[alternate(q,p,t) for p,d,e in ps]
        orbit_controls(ps[::max(1,R//16)],t)
        forbidden=[sum(sym(l,p)<<i for i,(p,d,e) in enumerate(ps)) for l in primerange(3,Y+1)]
        M=cols(rr,t)
        assert rank(forbidden+M)-rank(forbidden)==8
        dual=annihilators(forbidden,M)
        print("anchor",q,K,e,R,Y,"ranks",rank(forbidden),rank(forbidden+M),
              "probe range",ps[0][0],ps[-1][0],
              "dual Hamming weights",[v.bit_count() for v in dual])
        if q==19:
            Y2=3500
            fs=[sum(sym(l,p)<<i for i,(p,d,e) in enumerate(ps))
                for l in primerange(3,Y2+1)]
            assert rank(fs)==487
            extra=sum(sym(3623,p)<<i for i,(p,d,e) in enumerate(ps))
            assert rank(forbidden+[extra])==505
            print("recurring panel quotient dimension",R-rank(fs),
                  "next-cut quotient ceiling",R-rank(forbidden+[extra]))
            chosen=[]; data=[]
            for (p,d,e),r in zip(ps,rr):
                if rank(data+[r])>len(data):
                    data.append(r); chosen.append((p,d,r))
            print("eight exact Lean pivot rows",chosen,
                  "inverse combinations",annihilators([],cols(data,8)))
        else:
            forbidden2=forbidden+[sum(sym(683,p)<<i for i,(p,d,e) in enumerate(ps))]
            assert M[0]==forbidden2[-1] and rank(forbidden2+M)-rank(forbidden2)==7
            print("683 seed obstruction reproduced")


def multivariate(qs,p,other=False):
    ms=[*qs,prod(qs)**2]
    if not other:
        return sum(sym((pow(-2,m,p)-1)*pow(-3,-1,p),p)<<j for j,m in enumerate(ms))
    C=fmpz_mod_poly_ctx(p)
    x=C.gen()
    H=x+x*x*pow(2,-1,p)
    out=0
    for j,m in enumerate(ms):
        V=(x.pow_mod(m,H*(x-1))-1)//(x-1)
        out|=sym(pow(2,1-m,p)*int(H.monic().resultant(V)),p)<<j
    return out


def multivariate_check():
    qs=(7,11,17)
    n=prod(qs)**2
    N=1<<20
    assert 6*N<=4*n<7*N
    probes=pocket(N,1,2,32)
    prove_pair_primes(probes,2)
    vals=[]
    for p,d,e in probes:
        assert n//p==2
        w=multivariate(qs,p)
        vals.append(w)
        assert w==multivariate(qs,p,other=True)
        a=root_exact(d,2)
        orbit=set()
        for j in range(4):
            for k in range(4):
                row_q=(qs[0]*pow(a,j,d)%d,
                       qs[1]*pow(-1,k&1,d)%d,
                       qs[2]*pow(-1,k>>1,d)%d)
                orbit.add(multivariate(row_q,p))
        assert orbit==set(range(16))
    assert rank(vals)==4
    print("multivariate actual rank",qs,n,len(probes),rank(vals))

def main():
    A=ArgumentParser(); A.add_argument("--search",action="store_true")
    args=A.parse_args()
    if args.search:
        print("seed",pocket(1<<29,1,8,64),flush=True)
        next(search())
    else:
        fixed_anchors()
        multivariate_check()


if __name__=="__main__":
    main()
