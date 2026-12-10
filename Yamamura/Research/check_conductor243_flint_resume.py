#!/usr/bin/env python3
"""Optional FLINT arithmetic backend for the existing C++ 243-term journal."""
import argparse
import fcntl
import hashlib
import os
from pathlib import Path
import struct
import tempfile

from flint import fmpz, fmpz_mod_ctx, fmpz_mod_poly_ctx

RAW = struct.Struct(">i")
U_SHA = "e807662be4d29369206517025e56f4ee098871c9d734cac8d26bfbde6aae0ab3"
FOLD_SHA = "bc2f0c42428f149720265ba0fcafda7baf74940fe9f88a30b290de66b44298f0"
# A synthetic product of width 54 at 16 million bits took 3.2 GiB peak.
# This is a conservative gate, not an OS memory bound.
MAX_LEAF_BITS = 54 * 16000000


def hashed_prefix(f, count):
    h = hashlib.sha256()
    while count:
        data = f.read(min(count, 1 << 20))
        if not data:
            raise ValueError("truncated hashed payload")
        count -= len(data)
        h.update(data)
    return h


def digest(path):
    with path.open("rb") as f:
        return hashed_prefix(f, path.stat().st_size).hexdigest()


def read_raw(f, limit):
    b = f.read(4)
    if len(b) != 4:
        raise ValueError("truncated GMP raw length")
    (k,) = RAW.unpack(b)
    if k < 0 or k > limit:
        raise ValueError("invalid GMP raw size")
    data = f.read(k)
    if len(data) != k:
        raise ValueError("truncated GMP raw coefficient")
    return int.from_bytes(data, "big")


def pack_raw(x):
    y = int(x)
    if y < 0:
        raise ValueError("invalid negative coefficient")
    out = y.to_bytes((y.bit_length()+7)//8,"big")
    return RAW.pack(len(out)), out


def columns(d, n):
    if d == 1 and n == 0:
        return (0,0,0,1)
    if d not in (81,27,9,3) or n not in (0,1,2,3):
        raise ValueError("invalid journal shape")
    h = d//3
    return tuple(h if n <= i+1 else 0 for i in range(3))+(h if n else 0,)


def read_state(path, identity, m, R):
    max_raw=(m.bit_length()+7)//8
    with path.open("rb") as f:
        n=path.stat().st_size-32
        if not 0 < n < 512+120*(max_raw+4):
            raise ValueError("invalid journal size")
        if hashed_prefix(f,n).digest()!=f.read(32):
            raise ValueError("journal digest mismatch")
        f.seek(0)
        header=f.readline(512).decode("ascii").split()
        if len(header)!=4 or header[:2]!=["YAMACUB-1",identity]:
            raise ValueError("journal input or branch mismatch")
        d,k=map(int,header[2:])
        out=[]
        for width in columns(d,k):
            values=[read_raw(f,max_raw) for _ in range(width)]
            if any(x>=m for x in values):
                raise ValueError("journal coefficient is not a residue")
            out.append(R(values))
        if f.tell()!=n:
            raise ValueError("journal payload size mismatch")
    return d,k,out


def write_state(path, identity, state):
    d,k,data=state
    h=hashlib.sha256()
    tmp=None
    try:
        with tempfile.NamedTemporaryFile(prefix=path.name+".tmp.",dir=path.parent,delete=False) as f:
            tmp=Path(f.name)
            def emit(payload):
                f.write(payload)
                h.update(payload)
            emit(f"YAMACUB-1 {identity} {d} {k}\n".encode("ascii"))
            for width,p in zip(columns(d,k),data,strict=True):
                if len(p)>width:
                    raise ValueError("invalid state polynomial degree")
                for i in range(width):
                    for segment in pack_raw(p[i]):
                        emit(segment)
            f.write(h.digest())
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp,path)
        fd=os.open(path.parent,os.O_RDONLY|os.O_DIRECTORY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)


def start(q, d, R):
    if d==1:
        return 1,0,[R([]),R([]),R([]),q]
    if d not in (81,27,9,3):
        raise ValueError("incorrect cubic length")
    return d,0,[R([int(q[j]) for j in range(k,d,3)]) for k in range(3)]+[R([])]


def step(state, z, R):
    d,k,parts=state
    if d==1:
        return state
    h=d//3
    G=R.gen()**h-R([z])
    a,b,c,o=parts
    if k==0:
        o=(a.mul_mod(b,G).mul_mod(c,G).left_shift(1)*(-3))%G
    else:
        v=parts[k-1]
        term=v.mul_mod(v,G).mul_mod(v,G).left_shift(k-1)%G
        parts[k-1]=R([])
        o+=term
    parts[3]=o
    if k==3:
        return start(o,h,R)
    return d,k+1,parts


def process(path, identity, m, z, part, steps):
    R=fmpz_mod_poly_ctx(m)
    lockfd=os.open(str(path)+".lock",os.O_CREAT|os.O_RDWR|os.O_NOFOLLOW,0o600)
    try:
        fcntl.flock(lockfd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        if path.exists():
            state=read_state(path,identity,m,R)
            print(f"resumed degree={state[0]} next term={state[1]}",flush=True)
        else:
            state=start(part(R),81,R)
            write_state(path,identity,state)
        for _ in range(steps):
            if state[0]==1:
                break
            if state[0]//3*m.bit_length() > MAX_LEAF_BITS:
                raise RuntimeError("FLINT leaf exceeds the measured-size gate; resume with the blocked replay")
            print(f"degree={state[0]} computing term={state[1]}",flush=True)
            state=step(state,z,R)
            write_state(path,identity,state)
            print(f"checkpointed degree={state[0]} next term={state[1]}",flush=True)
        if state[0]==1:
            return int(state[2][3][0])
        return None
    finally:
        os.close(lockfd)


def raw_fold(path, limit):
    with path.open("rb") as f:
        if f.readline()!=b"YAMARAM 26040609 243\n":
            raise ValueError("bad fold header")
        for _ in range(243):
            yield read_raw(f,limit)
        if f.read(1):
            raise ValueError("unexpected fold suffix")


def actual(args):
    if not args.journal.exists():
        raise ValueError("start the first large stage with the blocked C++ replay")
    if digest(args.upper)!=U_SHA or digest(args.fold)!=FOLD_SHA:
        raise ValueError("unexpected pinned harmonic input")
    with args.upper.open("rb") as f:
        m=read_raw(f,100_000_000)
        if f.read(1):
            raise ValueError("unexpected upper suffix")
    if m<=1 or pow(m%7,3,7)!=6:
        raise ValueError("unexpected upper-cofactor invariant")
    bound=(m.bit_length()+7)//8
    scalar=fmpz_mod_ctx(m)
    vals=[scalar(0) for _ in range(3)]
    for j,a in enumerate(raw_fold(args.fold,bound)):
        vals[j%3]+=scalar(a)
    A,B=vals[0]-vals[2], vals[1]-vals[2]
    y=-A/B
    if A+B*y!=0 or y*y+y+1!=0 or int(fmpz(int(2*y+1)).gcd(m))!=1:
        raise ValueError("invalid affine cubic root")
    if args.branch==2:
        y=-1-y
    z=int(y)
    print(f"canonical cube root; branch {args.branch}",flush=True)
    def part(R):
        f=iter(raw_fold(args.fold,bound))
        a=[next(f) for _ in range(81)]
        b=[next(f) for _ in range(81)]
        out=R([])
        for i in range(81):
            c=next(f)
            out[i]=int((scalar(a[i])-scalar(c))+y*(scalar(b[i])-scalar(c)))
            a[i]=b[i]=None
        # Exhaust the generator, so its trailing-data check is also executed.
        assert next(f,None) is None
        return out
    value=process(args.journal, U_SHA+"-"+FOLD_SHA+"-"+str(args.branch),m,z,part,args.steps)
    if value is None:
        print("INCOMPLETE: no branch gcd yet")
    else:
        g=int(fmpz(value).gcd(m))
        print(f"full conductor 243 branch {args.branch} gcd_bits={g.bit_length()} {'UNIT' if g==1 else 'NONUNIT'}")


def control(args):
    p=487; d=243
    root=next(r for u in range(2,p) if pow((r:=pow(u,(p-1)//d,p)),81,p)!=1)
    z=pow(root,81,p)
    F=[(i*i*137+i*419+23)%2741-1370 for i in range(d)]
    expected=1
    for j in range(1,d,3):
        u=pow(root,j,p);v=0
        for c in reversed(F):
            v=(v*u+c)%p
        expected=expected*v%p
    part=lambda R:R([(F[i]-F[i+162]+z*(F[i+81]-F[i+162]))%p for i in range(81)])
    got=process(args.journal,"synthetic-process-A",p,z,part,args.steps)
    if got is None:
        print("INCOMPLETE control")
    elif got!=expected:
        raise ArithmeticError("control differs from independent primitive roots")
    else:
        print("DONE independent root product",got)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest="mode",required=True)
    ctrl=sub.add_parser("control"); run=sub.add_parser("actual")
    for a in (ctrl,run):
        a.add_argument("journal",type=Path)
        a.add_argument("--steps",type=int,default=16,choices=range(17))
    run.add_argument("upper",type=Path);run.add_argument("fold",type=Path)
    run.add_argument("branch",type=int,choices=(1,2))
    args=p.parse_args()
    if args.mode=="control":
        control(args)
    else:
        actual(args)


if __name__=="__main__":
    main()
