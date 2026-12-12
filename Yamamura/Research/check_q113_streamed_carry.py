"""Exact h-half / zero-row carry for prime-square harmonic norms.

Form the first product in one process and save it. A fresh process
consumes that half, so high-series multiplication memory is released.
Use fresh paths for independent end-to-end replay. All operations
are exact over the integer cyclotomic presentation.
"""
from argparse import ArgumentParser
from pathlib import Path
from resource import getrusage,RUSAGE_SELF
from struct import pack,unpack
from time import monotonic
from flint import fmpz,fmpz_poly,ctx
from sympy import isprime
from check_q113_modular_cross import data,save

CHECKPOINT=None

def streamed(q,k,modulus=None,block=3072):
    n=q**k;w=q**(k-1);d=n-w
    m=fmpz(modulus) if modulus else None
    def finish(F):
        # Store and release one coefficient at a time to avoid simultaneously
        # keeping the dense folded vector, a temporary list, and output.
        P=fmpz_poly([0]*(d-1)+[1])
        half=None if m is None else m//2
        for i in range(d):
            x=F[i]-F[d+i%w]
            F[i]=fmpz(0)
            P[i]=x if m is None else (x+half)%m-half
        return P
    def fold(a):
        F=[fmpz(0)]*n
        for i,x in enumerate(a):F[i%n]+=x
        return finish(F)
    def twist(a,k):
        F=[fmpz(0)]*n
        for i,x in enumerate(a):F[i*k%n]=x
        return finish(F)
    def multiply(a,b):
        t=monotonic()
        if max(len(a),len(b))<=block:return fold(a*b)
        F=[fmpz(0)]*n
        # Extract bounded slices lazily, never a whole second copy of
        # both operands plus the output coefficient array.
        for i in range(0,len(a),block):
            u=fmpz_poly([a[j] for j in range(i,min(len(a),i+block))])
            for j in range(0,len(b),block):
                v=fmpz_poly([b[k] for k in range(j,min(len(b),j+block))])
                z=u*v
                for s,c in enumerate(z):F[(i+j+s)%n]+=c
                del z,v
            del u
        h=finish(F)
        if q>7:
            print('stream product',q,max(len(a),len(b)),round(monotonic()-t,2),
                  getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
        return h
    def orbit(a,h,g):
        if h==1:return a
        path=(CHECKPOINT/f'q{q}-h{h}.hex') if (
            CHECKPOINT is not None and k==2 and h in (14,28)) else None
        if path is not None and path.exists():
            with path.open() as src:
                P=fmpz_poly([fmpz(int(s,16)) for s in src])
            print('restored wild segment',q,h,flush=True)
            return P
        b=orbit(a,h//2,g)
        c=multiply(b,twist(b,pow(g,h//2,n)))
        del b
        if h%2:c=multiply(c,twist(a,pow(g,h-1,n)))
        if path is not None:
            temp=path.with_suffix('.unfinished')
            with temp.open('w') as out:
                for x in c:out.write(hex(int(x))+'\n')
            temp.replace(path)
            print('saved wild segment',q,h,flush=True)
        return c
    return fold,orbit,multiply,twist

def writepoly(path,F):
    t=path.with_suffix(".unfinished.bin")
    with t.open("wb") as out:
        out.write(pack(">I", len(F)))
        for coef in F:
            c=int(coef)
            b=abs(c).to_bytes(max(1,(c.bit_length()+7)//8),"big")
            out.write(pack(">I",2*len(b)+(c<0)))
            out.write(b)
    t.replace(path)

def loadpoly(path,d):
    with path.open("rb") as source:
        n=unpack(">I",source.read(4))[0]
        assert 0<n<=d
        P=fmpz_poly([0]*(n-1)+[1])
        for i in range(n):
            length,negative=divmod(unpack(">I",source.read(4))[0],2)
            b=source.read(length)
            assert len(b)==length
            v=int.from_bytes(b,"big")
            P[i]=-v if negative else v
        assert not source.read(1)
    return P

def slab_complement(B,A,q,bits):
    # B has much larger coefficients than A. Cutting only B's coefficient
    # heights lets every native multiplication use the whole exponent width.
    n=q*q; d=n-q
    F=[fmpz(0)]*n
    bmax=max(x.bit_length() for x in B)
    m=(1<<bits)-1
    begin=monotonic()
    for shift in range(0,bmax,bits):
        Q=[]
        for x in B:
            i=int(x)
            v=(abs(i)>>shift)&m
            Q.append(-v if i<0 else v)
        P=fmpz_poly(Q)*A
        del Q
        for j,z in enumerate(P):
            F[j%n]+=z<<shift
        del P
        print("height slab",q,shift,bmax,monotonic()-begin,getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
    out=fmpz_poly([0]*(d-1)+[1])
    for j in range(d):
        z=F[j]-F[d+j%q]
        F[j]=fmpz(0)
        out[j]=z
    return out

if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--q",type=int,default=113)
    p.add_argument("--half",type=Path,required=True)
    p.add_argument("--row",type=Path)
    p.add_argument("--block",type=int,default=2560)
    p.add_argument("--checkpoints",type=Path)
    p.add_argument("--threads",type=int,default=2)
    p.add_argument("--chunkbits",type=int,default=0)
    p.add_argument("--stage",choices=("half","carry"),required=True)
    a=p.parse_args()
    q=a.q; h=(q-1)//2
    assert isprime(q) and q>=5
    t0=monotonic()
    ctx.threads=a.threads
    CHECKPOINT=a.checkpoints if a.stage=="half" else None
    if CHECKPOINT is not None:CHECKPOINT.mkdir(parents=True,exist_ok=True)
    fold,orbit,mul,twist=streamed(q,2,block=a.block)
    n,c=data(q)
    A=fold(c)
    t=pow(1+q,h,n)
    if a.stage=="half":
        B=orbit(A,h,1+q)
        print("formed half",q,len(B),monotonic()-t0,getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
        writepoly(a.half,B)
        print("saved binary half",q,a.half.stat().st_size,monotonic()-t0,flush=True)
    else:
        assert a.row is not None
        B=loadpoly(a.half,q*q-q)
        print("restored binary half",q,len(B),monotonic()-t0,flush=True)
        C0=slab_complement(B,twist(A,t),q,a.chunkbits) if a.chunkbits else mul(B,twist(A,t))
        del A
        print("unrotated complementary product",q,monotonic()-t0,getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
        row=[fmpz(0)]*q
        for j in range(q):
            P=fmpz_poly([B[i] for i in range(j,len(B),q)])
            Q=fmpz_poly([C0[i] for i in range((-j)%q,len(C0),q)])
            R=P*Q
            shift=0 if j==0 else (1-h*j)%q
            for i,v in enumerate(R):row[(i+shift)%q]+=v
        del B,C0
        D=streamed(q,1)[0](row)
        save(a.row,D)
        print("saved exact condensed row",q,a.row.stat().st_size,monotonic()-t0,getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
