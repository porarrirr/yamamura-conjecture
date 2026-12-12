#!/usr/bin/env python3
"""Exact cyclotomic arithmetic using CRT axes and projected norm products."""
from itertools import product
from math import lcm
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from struct import pack,unpack
import resource
from functools import lru_cache
from time import monotonic
from sympy import factorint, divisors, primitive_root
from flint import fmpz, fmpz_poly as Z
import os

class Tensor:
    def __init__(self,d):
        assert d>=1 and d%2
        self.d=d
        self.factors={int(q):int(e) for q,e in factorint(d).items()}
        dims=[q**e for q,e in self.factors.items()]
        self.dims=dims
        strides=[]
        s=1
        for u in dims:
            strides.append(s)
            s*=u
        assert s==d
        self.indices=[sum((j%u)*k for u,k in zip(dims,strides)) for j in range(d)]
        live=dims.copy()
        ops=[]
        for j,(q,e) in enumerate(self.factors.items()):
            s=strides[j]
            di=dims[j]
            h=di//q
            stop=di-h
            axes=[k for k in range(len(dims)) if k!=j]
            for ys in product(*(range(live[k]) for k in axes)):
                start=sum(strides[k]*y for k,y in zip(axes,ys))
                for u in range(h):
                    r=start+s*u
                    ops.append((r+s*stop,r,s*h,q-1))
            live[j]=stop
        self.ops=ops

    def reduce_cyclic(self,c):
        d=self.d
        raw=[fmpz(0)]*d
        for i,a in enumerate(c):
            if a:
                j=self.indices[i%d]
                raw[j]+=a
        for top,lo,step,count in self.ops:
            v=raw[top]
            if v:
                for k in range(count):
                    raw[lo+step*k]-=v
                raw[top]=fmpz(0)
        return Z([raw[j] for j in self.indices])

    def reduce(self,A):
        return self.reduce_cyclic(A.coeffs())

    def translate(self,A,u):
        P=A.coeffs()
        out=[fmpz(0)]*self.d
        for i,a in enumerate(P):
            if a:out[i*u%self.d]=a
        return self.reduce_cyclic(out)

    def conjugate(self,V,u):
        return tuple(self.translate(p,u) for p in V)

    def conv(self,A,B):
        d=self.d
        if A.is_zero() or B.is_zero():
            return [fmpz(0)]*d
        if A.degree()==0:
            return (A[0]*B).coeffs()
        if B.degree()==0:
            return (A*B[0]).coeffs()
        bits=A.height_bits()+B.height_bits()+24
        cap=int(os.environ.get("TENSOR_BLOCK_BYTES","67108864"))
        size=max(8,4*cap//bits)
        if (A.length()+B.length())*bits<=8*cap:
            return (A*B).coeffs()
        v=[fmpz(0)]*d
        ac,bc=A.coeffs(),B.coeffs()
        for i in range(0,len(ac),size):
            a=Z(ac[i:i+size])
            if a.is_zero():
                continue
            for j in range(0,len(bc),size):
                b=Z(bc[j:j+size])
                if b.is_zero():
                    continue
                for k,c in enumerate(a*b):
                    v[(i+j+k)%d]+=c
        return v

    def mul(self,A,B):
        out=[self.reduce_cyclic(self.conv(A[0],B[0]))]
        for a,b in zip(A[1:],B[1:]):
            v=self.conv(a,B[0])
            w=self.conv(A[0],b)
            n=max(len(v),len(w))
            out.append(self.reduce_cyclic([(v[i] if i<len(v) else 0)+(w[i] if i<len(w) else 0)
                                           for i in range(n)]))
        return tuple(out)

    def orbit(self,A,u,h):
        if h==1:
            return A
        t=h//2
        B=self.orbit(A,u,t)
        C=self.mul(B,self.conjugate(B,pow(u,t,self.d)))
        if h%2:
            C=self.mul(C,self.conjugate(A,pow(u,h-1,self.d)))
        return C

    def subset_pair(self,A,u,h):
        k=h//2
        assert k>=1
        left=self.orbit(A,u,k)
        right=self.mul(left,self.conjugate(A,pow(u,k,self.d))) if h%2 else left
        return left,self.conjugate(right,pow(u,k,self.d))

    def project(self,A,B,q):
        """Projected final product of an invariant relative norm."""
        m=self.d//q
        low=tensor(m)
        AA=[[Z(c[j::q]) for j in range(q)] for c in map(Z.coeffs,A)]
        BB=[[Z(c[j::q]) for j in range(q)] for c in map(Z.coeffs,B)]
        def coeff(P,Q,r):
            # Product channel r, expressed in Y=X^q.
            H=[fmpz(0)]*m
            for i,a in enumerate(P):
                j=(r-i)%q
                carry=int(i+j>=q)
                if a.is_zero() or Q[j].is_zero():
                    continue
                for k,v in enumerate(low.conv(a,Q[j])):
                    if v:
                        H[(k+carry)%m]+=v
            return Z(H)
        def channel(r):
            vals=[coeff(AA[0],BB[0],r)]
            for x,y in zip(AA[1:],BB[1:]):
                vals.append(coeff(x,BB[0],r)+coeff(AA[0],y,r))
            return vals
        vals=channel(0)
        if self.factors[q]==1:
            # Tensor projection along the deleted tame axis subtracts the
            # omitted q-axis coordinate, with the other axes unchanged.
            k=(q-1)*pow(m,-1,q)%q
            h=(k*m-(q-1))//q
            extra=channel(q-1)
            assert 0<=h<m
            vals=[a-rotate(b,-h,m) for a,b in zip(vals,extra)]
        return tuple(low.reduce(p) for p in vals)

    def descend(self,A,q):
        d=self.d
        m=d//q
        if self.factors[q]>1:
            u=1+m
            h=q
        else:
            from sympy import primitive_root
            g=int(primitive_root(q))
            h=q-1
            u=1+m*((g-1)*pow(m,-1,q)%q)
        l,r=self.subset_pair(A,u,h)
        return self.project(l,r,q)

def rotate(z,j,m):
    v=[fmpz(0)]*m
    for i,a in enumerate(z):
        if a:v[(i+j)%m]+=a
    return Z(v)

def wild_cubic(low,U,V,W,third_jet=False):
    """Relative norm of U+XV+X²W for X³=Y, jets 1 and optionally 1-X."""
    def mul(a,b):
        return low.reduce_cyclic(low.conv(a,b))
    def shift(a,k):
        return low.reduce(a.left_shift(k))
    U2=mul(U,U)
    YVW=shift(mul(V,W),1)
    J=3*(U2-YVW)
    N=mul(U,U2-3*YVW)
    del U2,YVW
    N=low.reduce(N+shift(mul(mul(V,V),V),1))
    N=low.reduce(N+shift(mul(mul(W,W),W),2))
    if not third_jet:
        return N,J
    JV=3*shift(mul(V,V)-mul(U,W),1)
    return N,J,low.reduce(J-JV)


def harmonic_sections(n,d,q):
    assert n%d==0 and d%q==0
    L=lcm(*range(1,n+1))
    low=tensor(d//q)
    polys=[]
    for r in range(q):
        a=[0]*(d//q)
        a[0]=0 if r else L
        for j in range(r or q,n+1,q):
            a[(j//q)%(d//q)]+=L//j
        polys.append(low.reduce(Z(a)))
    return polys


@lru_cache(maxsize=64)
def tensor(d):
    return Tensor(d)

def norm(d,A,trace=False):
    e=tensor(d)
    V=tuple(e.reduce(a) for a in A)
    t=monotonic()
    while d>1:
        e=tensor(d)
        qs=[q for q,a in e.factors.items() if a>1] or list(e.factors)
        q=min(qs)
        V=e.descend(V,q)
        d//=q
        if trace:
            print("relative step",q,"remaining",d,
                  [u.height_bits() for u in V],
                  round(monotonic()-t,3),flush=True)
    assert all(a.degree()<=0 for a in V)
    return tuple(a[0] for a in V)

def harmonic(n,d,L=None):
    if L is None:
        L=lcm(*range(1,n+1))
    a=[0]*d
    a[0]=L
    for j in range(1,n+1):a[j%d]+=L//j
    return Z(a)

def small_controls():
    from sympy import cyclotomic_poly, Symbol
    for d in (3,5,7,9,21,33,45,49,63,77,99,105,147,231,441):
        P=Z(list(map(int,reversed(cyclotomic_poly(d,Symbol('x'),polys=True).all_coeffs()))))
        A=Z([(-1)**j*(j+1)**2+1 for j in range(d)])
        B=Z([j%7-2 for j in range(d)])
        C=Z([1,-1])
        t=tensor(d)
        assert (t.reduce(A)-A)%P==Z()
        assert (t.mul((t.reduce(A),),(t.reduce(B),))[0]-A*B)%P==Z()
        w,j,k=norm(d,(A,B,C))
        assert w==P.resultant(A)
        if d%9==0:
            c=[Z(A.coeffs()[r::3]) for r in range(3)]
            v=wild_cubic(tensor(d//3),*c,third_jet=True)
            cv=tuple(t.reduce(z) for z in (A,Z([1]),Z([1,-1])))
            assert v==t.descend(cv,3),(d,"wild cubic")
        # Exact coefficient of T via interpolation, enough for independent replay.
        from fractions import Fraction
        # [T] prod_{i=0}^{r-1}(T-i) = (-1)^(r-1)*(r-1)!.
        for V,target in ((B,j),(C,k)):
            data=[int(P.resultant(A+i*V)) for i in range(P.degree()+1)]
            v=Fraction(0)
            for r in range(1,len(data)):
                data=[y-x for x,y in zip(data,data[1:])]
                v+=Fraction((-1)**(r-1)*data[0],r)
            assert v==int(target),(d,v,target)
        print("ok",d,flush=True)


def write_record(path,d,polys):
    temp=path.with_suffix(".tmp")
    with temp.open("wb") as f:
        f.write(pack("<II",d,len(polys)))
        for P in polys:
            f.write(pack("<I",P.length()))
            for c in P:
                x=int(c)
                k=max(1,(x.bit_length()+8)//8)
                f.write(pack("<I",k))
                f.write(x.to_bytes(k,"little",signed=True))
    temp.replace(path)


def read_record(path):
    with path.open("rb") as f:
        d,count=unpack("<II",f.read(8))
        polys=[]
        for _ in range(count):
            j,=unpack("<I",f.read(4))
            a=[]
            for _ in range(j):
                k,=unpack("<I",f.read(4))
                b=f.read(k)
                assert len(b)==k
                a.append(int.from_bytes(b,"little",signed=True))
            polys.append(Z(a))
        assert not f.read(1)
    return d,tuple(polys)


def digest(n):
    b=abs(int(n)).to_bytes(max(1,(n.bit_length()+7)//8),"big")
    return sha256(b).hexdigest()


def resume_norm(d,A,path=None):
    t=monotonic()
    while d>1:
        e=tensor(d)
        q=min([q for q,a in e.factors.items() if a>1] or list(e.factors))
        A=e.descend(A,q)
        d//=q
        if path:
            write_record(path,d,A)
        print("completed relative step",q,d,
              [a.height_bits() for a in A],round(monotonic()-t,2),
              "peak KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    assert all(a.degree()<=0 for a in A)
    return tuple(a[0] for a in A)


def good_part(g,n):
    while (p:=g.gcd(n))>1:
        g//=p
    return g


def modular_packet_controls(n,d,values,L=None):
    """Independent norm via resultant and jet via trace of a modular inverse."""
    from flint import nmod_poly as F
    from sympy import mobius
    if L is None:
        L=lcm(*range(1,n+1))
    ds=list(map(int,divisors(d)))
    traces=[0]*d
    for h in ds:
        c=h*int(mobius(d//h))
        if c:
            for j in range(0,d,h):
                traces[j]+=c
    checked=0
    for p in (1000000007,1000000009,998244353):
        assert p>n
        X=F([0,1],p)
        C={}
        for e in ds:
            u=X**e-1
            for h in ds:
                if h>=e:
                    break
                if e%h==0:
                    u,R=divmod(u,C[h])
                    assert R.is_zero()
            C[e]=u
        inv=[0,1]+[0]*(n-1)
        for i in range(2,n+1):
            inv[i]=-(p//i)*inv[p%i]%p
        ell=L%p
        a=[0]*d
        a[0]=ell
        for i in range(1,n+1):
            a[i%d]=(a[i%d]+ell*inv[i])%p
        A=F(a,p)
        P=C[d]
        w=int(P.resultant(A))
        assert values[0]%p==w,(n,d,p,"norm")
        if not w:
            continue
        g,B,_=A.xgcd(P)
        assert g==F([1],p)
        for i,b in enumerate((B,B*(1-X))[:len(values)-1],1):
            j=w*sum(int(u)*traces[k] for k,u in enumerate(b%P))%p
            assert values[i]%p==j,(n,d,p,"jet",i)
        checked+=1
    assert checked>=2
    return checked


def audit(n,limit,store):
    L=lcm(*range(1,n+1))
    out=[]
    hits=[]
    for d in map(int,divisors(n)):
        if d<=1 or d>limit:
            continue
        t=monotonic()
        W,J=norm(d,(harmonic(n,d,L),Z([1])))
        modular_packet_controls(n,d,(W,J),L)
        g=good_part(W.gcd(J),n)
        cross=[(e,h) for e,V in out if (h:=good_part(W.gcd(V),n))>1]
        if g>1:
            hits.append((d,d,g))
        hits.extend((e,d,h) for e,h in cross)
        print("packet",d,W.bit_length(),J.bit_length(),g,cross,
              digest(W),digest(J),round(monotonic()-t,2),flush=True)
        if store:
            write_record(store/f"packet-{d}.tensor",d,(Z([W]),Z([J])))
        out.append((d,W))
    if n==53361 and limit==693:
        assert hits==[(7,21,43)],hits


def audit_records(n,store):
    expected=set(map(int,divisors(n)))-{1}
    out=[]
    for p in store.glob("packet-*.tensor"):
        d,V=read_record(p)
        assert d in expected and all(a.degree()<=0 for a in V) and len(V)>=2
        W,J=(a[0] for a in V[:2])
        assert W != 0
        modular_packet_controls(n,d,tuple(a[0] for a in V))
        print("internal",d,good_part(W.gcd(J),n),flush=True)
        for e,U in out:
            g=good_part(W.gcd(U),n)
            if g>1:
                print("cross",e,d,g,flush=True)
        out.append((d,W))
    ds={d for d,_ in out}
    assert len(ds)==len(out)
    print("missing conductors",sorted(expected-ds),flush=True)


def high_involution_screen(bound=10**8,jobs=6,odd=False):
    from multiprocessing import Pool
    from sympy import isprime
    from sympy.ntheory.modular import crt
    rows=[]
    counts={}
    for n,qs in ((53361,(3,7,11)),(56169,(3,79))):
        ms=[q*q for q in qs]
        if odd:
            cs={int(crt(ms,ss)[0]) for f in (3,5)
                for ss in product(*([x for x in range(1,m) if pow(x,f,m)==1]
                                    for m in ms))}-{1}
        else:
            cs={int(crt(ms,ss)[0]) for ss in product((-1,1),repeat=len(qs))}
        cs=sorted(cs)
        cand=[(n,p) for r in cs for p in range(r,bound+1,n)
              if p>100000 and isprime(p)]
        counts[n]=len(cand)
        rows.extend(cand)
    bad=[]
    with Pool(jobs) as pool:
        for n,p,a in pool.imap_unordered(screen_one,rows,chunksize=4):
            if a is not None:
                bad.append((n,p,a))
    print("order 3/5 bank" if odd else "involution bank",bound,counts,sorted(bad),flush=True)
    if bound==10**8:
        assert counts==({53361:2454,56169:1249} if odd else {53361:1647,56169:610})
        assert not bad


def screen_one(row):
    from flint import nmod_poly as F
    n,p=row
    inv=[1,1]+[0]*(n-1)
    for i in range(2,n+1):
        inv[i]=(p-(p//i)*inv[p%i])%p
    X=F([0,1],p)
    g=F(inv,p).gcd(X**n-1)
    if not g(1):
        g=g//(X-1)
    return n,p,str(g) if g.degree()>=2 else None


if __name__=="__main__":
    ap=ArgumentParser(__doc__)
    ap.add_argument("--audit-231-through",type=int)
    ap.add_argument("--store",type=Path)
    ap.add_argument("--join-231",type=Path)
    ap.add_argument("--packet-231",type=int)
    ap.add_argument("--top-231",action="store_true")
    ap.add_argument("--cubic-first",action="store_true")
    ap.add_argument("--resume",type=Path)
    ap.add_argument("--checkpoint",type=Path)
    ap.add_argument("--third-jet",action="store_true")
    ap.add_argument("--involution-bank",type=int)
    ap.add_argument("--odd-order-bank",type=int)
    args=ap.parse_args()
    if args.store:
        args.store.mkdir(parents=True,exist_ok=True)
    small_controls()
    if args.audit_231_through:
        audit(53361,args.audit_231_through,args.store)
    if args.packet_231:
        n=53361
        d=args.packet_231
        assert d>1 and n%d==0
        U=(harmonic(n,d),Z([1]))
        if args.third_jet:
            U+=(Z([1,-1]),)
        result=norm(d,U,trace=True)
        modular_packet_controls(n,d,result)
        print("packet",d,[(x.bit_length(),digest(x)) for x in result],
              "internal gcd",good_part(result[0].gcd(result[1]),n),flush=True)
        if args.store:
            write_record(args.store/f"packet-{d}.tensor",d,tuple(Z([x]) for x in result))
    if args.top_231:
        if args.resume:
            d,V=read_record(args.resume)
            assert 53361%d==0
        elif args.cubic_first:
            from time import time
            start=time()
            d=53361//3
            print("begin streaming wild cubic",d,flush=True)
            V=wild_cubic(tensor(d),*harmonic_sections(53361,53361,3),
                         third_jet=args.third_jet)
            if args.checkpoint:
                write_record(args.checkpoint,d,V)
            print("first wild cubic complete",d,round(time()-start,2),
                  [a.height_bits() for a in V],
                  "peak KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        else:
            d=53361
            A=tensor(d).reduce(harmonic(d,d))
            V=(A,Z([1]))
            if args.third_jet:
                V+= (Z([1,-1]),)
        result=resume_norm(d,V,args.checkpoint)
        modular_packet_controls(53361,53361,result)
        print("top packet",[(x.bit_length(),digest(x)) for x in result],
              "internal gcd",good_part(result[0].gcd(result[1]),53361),flush=True)
        if args.store:
            write_record(args.store/"packet-53361.tensor",53361,tuple(Z([x]) for x in result))
    if args.join_231:
        audit_records(53361,args.join_231)
    if args.odd_order_bank:
        high_involution_screen(args.odd_order_bank,odd=True)
    if args.involution_bank:
        high_involution_screen(args.involution_bank)
