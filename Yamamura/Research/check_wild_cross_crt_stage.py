"""Exact first 7-contraction by many word-size residue fields and a CRT tree."""
from ctypes import CDLL, POINTER, c_int, c_uint64
from functools import cache
from hashlib import sha256
from pathlib import Path
from os import environ
from math import prod
from multiprocessing import Pool
from sys import argv
from time import monotonic
from flint import fmpz,fmpz_poly,nmod_poly
from sympy import factorint,nextprime
from check_frobenius_row_cross_cut import N,L,phi,rel_norm,chart_modulus
from check_real_half_packet_norm import real_norm


def target_bound(n,d,q,k=0):
    rad=prod(factorint(d))
    C=fmpz_poly(phi(rad))
    x=fmpz_poly([0,1])
    extra=max((abs(a).bit_length() for i in range(rad)
               for a in ((x**i)%C).coeffs()),default=1)
    # Folded numerator coefficients are bounded by L*(n+1). Every cyclic
    # product coefficient sees at most d^(q-1) terms. Per stride the
    # final cyclotomic remainder is a sum of at most rad monomial remainders.
    e=1 if k==0 else 2*3**(k-1)
    return q*e*(L(n).bit_length()+(n+1).bit_length())+rad.bit_length()+extra+2


def residue_job(task):
    n,d,q,p,k=task
    m=3**k
    c=[[0]*d for _ in range(m)]; c[0][0]=1
    v=[1]*(n+1)
    for j in range(2,n+1):
        v[j]=-(p//j)*v[p%j]%p
    for j in range(1,n+1):c[j%m][j%d]+=v[j]
    l=int(L(n)%p)
    C=nmod_poly(phi(d),p)
    rows=[nmod_poly([z*l%p for z in a],p)%C for a in c]
    if k==0:
        A=rows[0]
    elif k==1:
        u,v=rows[0]-rows[2], rows[1]-rows[2]
        A=(u*u-u*v+v*v)%C
    else:
        assert k==2
        def lift(i):return rows[i]-rows[i+6],rows[i+3]-rows[i+6]
        def mul(U,V):
            a,b=U;x,y=V
            f=a*x% C;g=b*y% C
            h=(a+b)*(x+y)% C
            return (f-g)%C,(h-f-2*g)%C
        def cube3(U):return mul(mul(U,U),U)
        def multw(U):return -U[1],U[0]-U[1]
        a,b,c=[lift(i) for i in range(3)]
        S0,S1=zip(cube3(a),multw(cube3(b)),multw(multw(cube3(c))))
        u,w=sum(S0),sum(S1)
        v,z=multw(mul(mul(a,b),c))
        u,w=(u-3*v)%C,(w-3*z)%C
        A=(u*u-u*w+w*w)%C
    def auto(A,g):
        v=[0]*d
        for i,z in enumerate(A.coeffs()):v[i*g%d]=int(z)
        return nmod_poly(v,p)%C
    def orb(A,g,k):
        if k==1:return A
        j=k//2; B=orb(A,g,j)
        T=(B*auto(B,pow(g,j,d)))%C
        return (T*auto(A,pow(g,k-1,d)))%C if k%2 else T
    B=orb(A,1+d//q,q)
    assert all(int(z)==0 for i,z in enumerate(B.coeffs()) if i%q)
    return p,[int(B[i*q]) for i in range(C.degree()//q)]


@cache
def split_engine(path):
    fn=CDLL(path).split_coeffs
    fn.argtypes=[c_int,c_int,c_int,c_int,c_uint64,c_uint64,POINTER(c_uint64)]
    fn.restype=c_int
    return fn


def split_residue_job(task):
    n,d,q,p,k=task
    e=d//q
    B=(c_uint64*e)()
    fn=split_engine(environ["YAM_SPLIT_DFT"])
    assert fn(n,d,q,k,p,int(L(n)%p),B)==1
    C=nmod_poly(phi(e),p)
    T=nmod_poly(list(B),p)%C
    return p,[int(T[j]) for j in range(C.degree())]


def split_primes(count,d):
    step=2*d
    p=(2**60//step)*step+1
    for _ in range(count):
        p+=step
        while not fmpz(p).is_prime():
            p+=step
        assert p<2**61
        yield p


def split_controls():
    for n,d,q,k in [(441,147,7,0),(147,49,7,1),(441,49,7,2),
                    (N,5929,7,0),(N,5929,7,1),(N,5929,7,2)]:
        for p in split_primes(8,d*3**k):
            t=(n,d,q,p,k)
            assert split_residue_job(t)==residue_job(t)
    print("48 split CRT/reference residue comparisons passed",flush=True)


def compose(A,B):
    P,a=A; R,b=B
    inv=fmpz(pow(int(P%R),-1,int(R)))
    return P*R,[x+P*((y-x)*inv%R) for x,y in zip(a,b)]


def primes(k):
    x=2**60+7
    for _ in range(k):
        x=int(nextprime(x))
        yield x


def crt_stage(n,d,q,workers=5,bench=None,k=0):
    B=target_bound(n,d,q,k)
    count=(B+61)//60
    if bench is not None:
        count=bench
    t=monotonic()
    print("CRT stage n,d,q",n,d,q,"bound",B,"moduli",count,flush=True)
    stack=[]
    split=bool(environ.get("YAM_SPLIT_DFT"))
    job=split_residue_job if split else residue_job
    ps=split_primes(count,d*3**k) if split else primes(count)
    if split:
        print("split-field DFT backend",flush=True)
    with Pool(workers) as pool:
        for j,(p,row) in enumerate(pool.imap(job,((n,d,q,p,k) for p in ps),chunksize=10)):
            level=0
            x=(fmpz(p),[fmpz(a) for a in row])
            while stack and stack[-1][0]==level:
                _,a=stack.pop()
                x=compose(a,x)
                level+=1
            stack.append((level,x))
            if j%500==499:
                print("CRT progress",j+1,round(monotonic()-t,2),flush=True)
    _,Z=stack.pop()
    while stack:
        _,U=stack.pop();Z=compose(U,Z)
    M,z=Z
    if bench is not None:
        print("benchmark modulus bits/coefficient count/seconds",M.bit_length(),len(z),round(monotonic()-t,2),flush=True)
        return None
    assert M.bit_length()>B+1
    H=M//2
    A=fmpz_poly([x if x<=H else x-M for x in z])
    assert A.height_bits()<B
    # Independent unused numerical field probes verify the reconstruction.
    for p in (1000003,1000033,1000037):
        _,a=residue_job((n,d,q,p,k))
        assert all(int(A[j]%p)==v for j,v in enumerate(a))
    print("exact CRT reconstructed",A.degree(),A.height_bits(),round(monotonic()-t,2),flush=True)
    return A


def save_stage(path,n,d,q,k,B):
    path=Path(path)
    temp=path.with_suffix(path.suffix+".tmp")
    digest=sha256()
    with temp.open("wb") as f:
        def put(line):
            f.write(line);digest.update(line)
        put(f"{n} {d} {q} {k}\n".encode("ascii"))
        for a in B.coeffs():
            put((format(int(a),"x")+"\n").encode("ascii"))
    temp.replace(path)
    return digest.hexdigest()


def load_stage(path,n,d,q,k,expected):
    digest=sha256()
    c=[]
    with Path(path).open("rb") as f:
        header=f.readline();digest.update(header)
        assert header.decode("ascii").split()==[str(v) for v in (n,d,q,k)]
        for line in f:
            digest.update(line)
            c.append(int(line,16))
    assert digest.hexdigest()==expected
    A=fmpz_poly(c)
    assert A.height_bits()<target_bound(n,d,q,k)
    for p in (1000003,1000033,1000037):
        _,a=residue_job((n,d,q,p,k))
        assert A.degree()<len(a) and all(int(A[j]%p)==v for j,v in enumerate(a))
    return A


def private_cofactor(Q,R):
    """Remove the entire prime-power support of R from Q, without factoring."""
    assert Q>0
    G=Q.gcd(R)
    S=G
    while True:
        T=Q.gcd(S*S)
        if T==S:
            break
        assert T>S and T%S==0
        S=T
    assert Q%S==0 and S%G==0
    C=Q//S
    assert C.gcd(S*R)==1
    return C


def peel_controls():
    for A,R,C in [(3**12*5*7**2,3*11,5*7**2),(45,15,1),(65,1,65),
                  (65,0,1),(3**7*7**4*29**3,3*7**2,29**3),(1,77,1)]:
        assert private_cofactor(fmpz(A),fmpz(R))==C
    print("six support saturation controls passed",flush=True)


def opt(label,default=None):
    return argv[argv.index(label)+1] if label in argv else default


if __name__=="__main__":
    if "--peel-controls" in argv:
        peel_controls()
    elif "--split-controls" in argv:
        split_controls()
    elif "--bench" in argv:
        crt_stage(N,5929,7,workers=int(opt("--workers",4)),bench=int(opt("--bench")),k=int(opt("--ternary",0)))
    elif "--actual" in argv:
        Q=chart_modulus()
        a=int(opt("--ternary",0))
        workers=int(opt("--workers",5))
        if "--resume" in argv:
            assert opt("--stage-sha256")
            B=load_stage(opt("--resume"),N,5929,7,a,opt("--stage-sha256"))
        else:
            B=crt_stage(N,5929,7,workers=workers,k=a)
            if opt("--stage-output"):
                digest=save_stage(opt("--stage-output"),N,5929,7,a,B)
                print("exact local stage SHA256",digest,flush=True)
        W=rel_norm(847,B,Q)
        G=Q.gcd(W)
        print("CRT cross",5929*3**a,"gcd bits",G.bit_length(),flush=True)
        if G>1:
            C=private_cofactor(Q,W)
            print("private relative to this packet: bits/nonsquare",
                  C.bit_length(),not C.is_square(),flush=True)
    else:
        from check_frobenius_row_cross_cut import original
        B=crt_stage(441,147,7,workers=2)
        assert rel_norm(21,B)==rel_norm(147,original(441,147))
        for a in [1,2]:
            n=49*3**a
            B=crt_stage(n,49,7,workers=2,k=a)
            assert rel_norm(7,B)==rel_norm(n,original(n,n))
