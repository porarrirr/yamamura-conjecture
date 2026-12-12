"""Exact even and order-seven upper support tests from an independent carry row."""
from argparse import ArgumentParser
from hashlib import sha1,sha256
from pathlib import Path
from resource import getrusage,RUSAGE_SELF
from runpy import run_path
from time import monotonic

from flint import fmpz,fmpz_poly,nmod_poly
from sympy import isprime,primitive_root


def periods(q,d,g):
    cosets=[[] for _ in range(d)]
    for j in range(q-1):
        cosets[j%d].append(pow(g,j,q))
    reps=[C[0] for C in cosets]
    tensor=[]
    for C in cosets:
        block=[]
        for E in cosets:
            counts=[0]*q
            for x in C:
                for y in E:counts[(x+y)%q]+=1
            block.append([(k,counts[r]-counts[0]) for k,r in enumerate(reps)
                          if counts[r]!=counts[0]])
        tensor.append(block)
    def encode(f):
        v=[f[r]-f[0] for r in reps]
        assert all(f[r]-f[0]==a for C,a in zip(cosets,v) for r in C)
        return v
    def rotate(v,k):
        return [v[(i-k)%d] for i in range(d)]
    def mul(x,y):
        res=[fmpz(0)]*d
        for i,a in enumerate(x):
            if not a:continue
            for j,b in enumerate(y):
                if not b:continue
                w=a*b
                for k,c in tensor[i][j]:
                    res[k]+=w*c
        return res
    def orbit(x,r,stride=1):
        if r==1:return x
        b=orbit(x,r//2,stride)
        v=mul(b,rotate(b,stride*(r//2)))
        return mul(v,rotate(x,stride*(r-1))) if r%2 else v
    return encode,rotate,mul,orbit,cosets


def inverse_norms(q,d,g,v,compressed):
    _,rotate,mul,orbit,_=periods(q,d,g)
    dual=rotate(v,d//2)
    a=[x+y for x,y in zip(v,dual)]
    b=[x-y for x,y in zip(v,dual)]
    if compressed and d>=4:
        # E^+ has half the dimension. Pair two anti terms first so all
        # remaining multiplications stay in E^+.
        _,_,_,half_orbit,_=periods(q,d//2,g)
        pair=mul(b,rotate(b,1))
        assert pair[:d//2]==pair[d//2:] and a[:d//2]==a[d//2:]
        U=half_orbit(a[:d//2],d//2)
        V=half_orbit(pair[:d//2],d//4,2)
    else:
        U=orbit(a,d//2)
        V=orbit(b,d//2)
    assert all(x==U[0] for x in U)
    assert all(x==(-1)**i*V[0] for i,x in enumerate(V))
    return -U[0],V[0]


def controls(q,g,cosets,D,j=None,value=None,plus=None,minus=None):
    d=len(cosets)
    ps=[];p=2*q+1
    while len(ps)<4:
        if isprime(p):ps.append(p)
        p+=2*q
    for p in ps:
        for a in range(2,p):
            z=pow(a,(p-1)//q,p)
            if z!=1:break
        roots=[pow(z,r,p) for r in range(q)]
        F=nmod_poly([int(w%p) for w in D],p)
        values=[int(F(x)) for x in roots]
        if j is not None:
            N=1
            for C in cosets:
                N=N*sum(values[r]*pow(roots[r],j,p) for r in C)%p
            assert N==value%p
        else:
            bet=[]
            for C in cosets:
                b=1
                for r in C:b=b*values[r]%p
                bet.append(b)
            A,B=1,1
            for x,y in zip(bet[:d//2],bet[d//2:]):
                A=A*(x+y)%p
                B=B*(x-y)%p
            gamma=sum((-1)**i*roots[r] for i,C in enumerate(cosets) for r in C)%p
            assert A==plus%p and B==minus*gamma%p


def run(q,D,base,block,which,compressed):
    t=monotonic()
    d=(q-1)&-(q-1)
    odd=(q-1)//d
    assert isprime(odd) and q>3
    g=int(primitive_root(q))
    encode,rotate,_,orbit,cosets=periods(q,d,g)
    fold,orbit_full,_,twist=base["operations"](q,1,block=block)
    D=fold(D)
    def mark(*v):
        print(*v,"elapsed",round(monotonic()-t,3),
              "peak KiB",getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
    if which in ("odd","both"):
        oth=[pow(g,d*i,q) for i in range(odd)]
        G=fmpz(0)
        for j in range(odd):
            r=fold(fmpz_poly([0]*j+[1])*D)
            T=fold(sum((twist(r,u) for u in oth),fmpz_poly([])))
            v=orbit(encode(T),d)
            assert all(a==v[0] for a in v)
            val=-v[0]  # sum of the nonidentity primitive root powers equals −1
            controls(q,g,cosets,D,j=j,value=val)
            G=G.gcd(val)
            mark("upper odd moment",q,j,val.bit_length(),"cap bits",G.bit_length(),
                 str(G) if G.bit_length()<500 else "large")
            if G==1:break
        if q==113:assert G==1
    if which in ("even","both"):
        beta=orbit_full(D,odd,pow(g,d,q))
        v=encode(beta)
        mark("upper CM projection",q,d,max(x.bit_length() for x in v))
        plus,minus=inverse_norms(q,d,g,v,compressed)
        controls(q,g,cosets,D,plus=plus,minus=minus)
        G=plus.gcd(minus)
        mark("upper even support cap",q,plus.bit_length(),minus.bit_length(),G.bit_length(),
             str(G) if G.bit_length()<500 else "large")
        if q==113:assert G==256
    for p in (2,q):
        P=nmod_poly([1]*q,p)
        T=nmod_poly([int(a%p) for a in D],p)
        assert P.gcd(T).degree()==0
    mark("upper 2 and ramified q excluded by direct gcd",q)


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--q",type=int,default=113)
    p.add_argument("--row",type=Path,required=True)
    p.add_argument("--base",type=Path,required=True)
    p.add_argument("--block",type=int,default=128)
    p.add_argument("--which",choices=("odd","even","both"),default="both")
    p.add_argument("--compressed-even",action="store_true")
    a=p.parse_args()
    blob=a.base.read_bytes()
    assert sha1(b"blob "+str(len(blob)).encode()+b"\0"+blob).hexdigest()==(
        "fac88980c13c7dcf3abaef5249d571297b2c99bd")
    if a.q==113:
        assert sha256(a.row.read_bytes()).hexdigest()==("c2ac59a2bde130f3df61c312a4e45080a118ea96840d6807a43bfb10d48f6f4e")
    D=fmpz_poly([fmpz(int(s,16)) for s in a.row.read_text().splitlines()])
    for q0 in (17,29,113):
        d0=(q0-1)&-(q0-1);g0=int(primitive_root(q0))
        sample=[fmpz(i*i-3*i+1) for i in range(d0)]
        assert inverse_norms(q0,d0,g0,sample,True)==inverse_norms(q0,d0,g0,sample,False)
    run(a.q,D,run_path(str(a.base)),a.block,a.which,a.compressed_even)
