"""Exact modular cross-conductor certificate, depending on pinned #723 helper."""
from argparse import ArgumentParser
from hashlib import sha1
from pathlib import Path
from resource import getrusage, RUSAGE_SELF
from runpy import run_path
from time import monotonic

from flint import fmpz, fmpz_poly, fmpz_mod_poly_ctx, nmod_poly
from sympy import isprime, primitive_root

def data(q):
    n=q*q
    L=fmpz(1)
    for i in range(2,n+1):
        L=L.lcm(i)
    c=[L+L//n]+[L//i for i in range(1,n)]
    return n,c

def carry(q,c,base,block,mark):
    """Only the invariant row of the q-factor product is required."""
    fold,orbit,mul,twist=base["operations"](q,2,block=block)
    h=(q-1)//2
    A=fold(c)
    t=pow(1+q,h,q*q)
    B=orbit(A,h,1+q)
    mark("half wild orbit")
    C=twist(mul(B,twist(A,t)),t)
    del A
    mark("complementary wild orbit")
    Y=fmpz_poly([0,1])
    row=fmpz_poly([])
    for j in range(q):
        P=fmpz_poly([B[i] for i in range(j,len(B),q)])
        Q=fmpz_poly([C[i] for i in range((-j)%q,len(C),q)])
        R=P*Q
        row+=R if not j else Y*R
    D=base["operations"](q,1)[0](row)
    mark("exact invariant row")
    return D

def resultant_unit_chain(F,G,modulus):
    """Resultant over a composite ring, only dividing by certified units."""
    C=fmpz_mod_poly_ctx(modulus)
    f,g=C(list(F)),C(list(G))
    value=fmpz(1)
    steps=0
    while g.degree()>0:
        u=fmpz(int(g.leading_coefficient()))
        z=u.gcd(modulus)
        if z!=1:
            raise ArithmeticError(("nonunit leading coefficient",g.degree(),str(z)))
        m,n=f.degree(),g.degree()
        r=f%g
        if r.is_zero():
            return fmpz(0),steps+1
        v=pow(int(u),m-r.degree(),int(modulus))
        value=value*v%modulus
        if m*n%2:
            value=(-value)%modulus
        f,g=g,r
        steps+=1
    if g.is_zero():
        return fmpz(0),steps
    return value*pow(int(g[0]),f.degree(),int(modulus))%modulus,steps

def save(path,P):
    path.parent.mkdir(parents=True,exist_ok=True)
    t=path.with_suffix(path.suffix+".tmp")
    with t.open("w") as out:
        for x in P:
            out.write(hex(int(x))+"\n")
    t.replace(path)

def run(q,base,block,path=None,fallback=False):
    start=monotonic()
    def mark(s):
        print(q,s,round(monotonic()-start,3),getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
    n,c=data(q)
    fold=base["operations"](q,1)[0]
    P=fmpz_poly([1]*q)
    W=P.resultant(fold(c))
    assert W>1
    print(q,"lower bits",W.bit_length(),"mod 5,8,113",W%5,W%8,W%113,flush=True)
    # Literal scan of primes p<=n congruent to 1 modulo q; the residue-order
    # premise for q=113 is the separate #723 theorem and computation.
    V=fmpz(W)
    pairs=[]
    for p in range(q+1,n+1,q):
        if V%p==0 and isprime(p):
            d=0
            while V%p==0:
                V//=p
                d+=1
            pairs.append((p,d))
    print("split lower primes <= n:",pairs,"residual mod 5,8",V%5,V%8,flush=True)
    if path is not None and path.exists():
        D=fmpz_poly([fmpz(int(s,16)) for s in path.read_text().splitlines()])
        mark("restored row")
    else:
        D=carry(q,c,base,block,mark)
        if path is not None:
            save(path,D)
    mark("begin modular resultant")
    # Separate unrelated unramified prime checks through an ordinary full upper resultant.
    Phi2=[int(i%q==0) for i in range(n-q+1)]
    for p in (65537,1000003,1000033):
        F=nmod_poly([int(x%p) for x in c],p)
        U=nmod_poly(Phi2,p)
        ref=int(U.resultant(F%U))
        assert nmod_poly([1]*q,p).resultant(nmod_poly([int(i%p) for i in D],p))==ref
    if q<=7:
        assert fmpz_poly(Phi2).resultant(fmpz_poly(c)%fmpz_poly(Phi2))==P.resultant(D)
    try:
        result,steps=resultant_unit_chain(P,D,W)
        print("unit chain steps:",steps,flush=True)
    except ArithmeticError as err:
        if not fallback:
            raise
        print("unit chain blocked; use division-free orbit:",err,flush=True)
        fold1,orbit1,_,_=base["operations"](q,1,modulus=W,block=24)
        Z=orbit1(fold1(D),q-1,int(primitive_root(q)))
        assert Z.degree()<=0
        result=Z[0]
    if q<=7:
        assert result%W==P.resultant(D)%W
    print("cross gcd",W.gcd(result),flush=True)
    mark("finished determinantal projection")
    # Nonsquare rational residual admits a private odd valuation above n if the full gcd is one.
    return W.gcd(result),pairs,V

if __name__=="__main__":
    a=ArgumentParser()
    a.add_argument("--base",type=Path,required=True)
    a.add_argument("--block",type=int,default=1024)
    a.add_argument("--q",type=int,default=113)
    a.add_argument("--row",type=Path)
    a.add_argument("--fallback",action="store_true")
    p=a.parse_args()
    src=p.base.read_bytes()
    H=sha1(b"blob "+str(len(src)).encode()+b"\0"+src).hexdigest()
    assert H=="fac88980c13c7dcf3abaef5249d571297b2c99bd"
    assert isprime(p.q) and p.q>=5
    z,L,V=run(p.q,run_path(str(p.base)),p.block,p.row,p.fallback)
    print("residual is square:",V.is_square(),flush=True)
