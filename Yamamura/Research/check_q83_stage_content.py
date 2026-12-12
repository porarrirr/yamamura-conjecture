"""Checkpointed exact upper quadratic norm at 83²; requires pinned #723 routines."""
from argparse import ArgumentParser
from hashlib import sha1
from math import lcm
from pathlib import Path
from resource import getrusage,RUSAGE_SELF
from runpy import run_path
from time import monotonic

from flint import fmpz,fmpz_poly,nmod_poly
from sympy import primitive_root


def save(path,P):
    if path is None:
        return
    path.parent.mkdir(parents=True,exist_ok=True)
    t=path.with_suffix(path.suffix+".tmp")
    with t.open("w") as out:
        for x in P:
            out.write(hex(int(x))+"\n")
    t.replace(path)


def load(path):
    with path.open() as inp:
        return [fmpz(int(s,16)) for s in inp if s.strip()]


def run(q,base,rowpath,coordpath,top_block,low_block):
    start=monotonic()
    n=q*q
    h=(q-1)//2
    L=fmpz(lcm(*range(1,n+1)))
    c=[L+L//n]+[L//i for i in range(1,n)]
    operations=base["operations"]
    fold1,orbit1,mul1,twist1=operations(q,1,block=low_block)
    g=int(primitive_root(q))
    if coordpath is not None and coordpath.exists():
        a,b=load(coordpath)
        print("restored projected coordinates",flush=True)
    else:
        if rowpath is not None and rowpath.exists():
            low=fmpz_poly(load(rowpath))
            print("restored carry row",flush=True)
        else:
            fold,orbit,mul,twist=operations(q,2,block=top_block)
            A=fold(c)
            shift=pow(1+q,h,n)
            B=orbit(A,h,1+q)
            C=twist(mul(B,twist(A,shift)),shift)
            print("high segments",f"{monotonic()-start:.2f}s",
                  "peak",getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
            Y=fmpz_poly([0,1])
            row=fmpz_poly([])
            for j in range(q):
                P=fmpz_poly([B[i] for i in range(j,len(B),q)])
                Q=fmpz_poly([C[i] for i in range((-j)%q,len(C),q)])
                R=P*Q
                row+=R if j==0 else Y*R
            del A,B,C,P,Q,R
            low=fold1(row)
            save(rowpath,low)
            print("carry row",f"{monotonic()-start:.2f}s",
                  "peak",getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
        rotation=g*g%q
        u=pow(rotation,h//2,q)
        P=orbit1(low,h//2,rotation)
        print("low half product",f"{monotonic()-start:.2f}s",
              "peak",getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
        Q=twist1(mul1(P,twist1(low,u)) if h%2 else P,u)
        print("low complementary product",f"{monotonic()-start:.2f}s",flush=True)
        def diagonal(j):
            return sum((P[i]*Q[(j-i)%q] for i in range(q)),fmpz(0))
        z,a,b=map(diagonal,(0,1,g))
        a,b=z-a,a-b
        save(coordpath,[a,b])
        print("quadratic coordinates",a.bit_length(),b.bit_length(),
              f"{monotonic()-start:.2f}s",flush=True)
    content=a.gcd(b)
    print("content",content,flush=True)
    D=q if q%4==1 else -q
    U=a*(a+b)-((D-1)//4)*b*b
    Phi2=fmpz_poly([int(i%q==0) for i in range(n-q+1)])
    for p in (5,7,11,19,97,101,103,1009,65537,1000003):
        F=nmod_poly([int(v%p) for v in c],p)
        P=nmod_poly([int(v%p) for v in Phi2],p)
        assert int(P.resultant(F%P))==U%p
    if q<=7:
        assert Phi2.resultant(fmpz_poly(c)%Phi2)==U
    Phi1=fmpz_poly([1]*q)
    V=Phi1.resultant(fold1(c))
    assert V>0 and U>0
    G=U.gcd(V)
    print(q,"norm bits",V.bit_length(),U.bit_length(),"mod5",
          V%5,U%5,"gcd",G,"peak",getrusage(RUSAGE_SELF).ru_maxrss,
          f"{monotonic()-start:.2f}s",flush=True)
    if q==83:
        assert V.bit_length()==816773 and V%5==3 and U%5==2 and G==1
    return content,G


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--base",type=Path,required=True)
    p.add_argument("--row",type=Path)
    p.add_argument("--coordinates",type=Path)
    p.add_argument("--q",type=int,default=83)
    p.add_argument("--top-block",type=int,default=2048)
    p.add_argument("--low-block",type=int,default=24)
    a=p.parse_args()
    src=a.base.read_bytes()
    H=sha1(b"blob "+str(len(src)).encode()+b"\0"+src).hexdigest()
    print("base blob",H,flush=True)
    assert H=="fac88980c13c7dcf3abaef5249d571297b2c99bd"
    result=run(a.q,run_path(str(a.base)),a.row,a.coordinates,a.top_block,a.low_block)
    assert result==(1,1)
