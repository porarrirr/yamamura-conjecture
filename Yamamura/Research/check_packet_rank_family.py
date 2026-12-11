#!/usr/bin/env python3
"""Exact low-support and dual character certificates for a full Q3 block."""
from math import gcd, isqrt
from pathlib import Path
from subprocess import check_output
from sys import argv
from sympy import Matrix, Poly, Symbol, isprime, sieve

X=Symbol("X")
A=9
K0=24
QSET=[q for q in sieve.primerange(1600,1900) if 6*2**K0<=36*q*q<7*2**K0]
G=Poly(sum(X**i for i in range(A)),X)

def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(a,b):
    x,y=a
    z,t=b
    return x*z-y*t,x*t+y*z-y*t
def sc(a,j):return j*a[0],j*a[1]
def cub(a):return mul(mul(a,a),a)
def quad_norm(a):
    x,y=a
    return x*x-x*y+y*y


def packet0_cubic(c):
    low=(sum(c[::3])-sum(c[2::3]),sum(c[1::3])-sum(c[2::3]))
    u,v,w=[(c[i]-c[i+6],c[i+3]-c[i+6]) for i in range(3)]
    t=add(add(cub(u),mul((0,1),cub(v))),mul((-1,-1),cub(w)))
    t=sub(t,sc(mul((0,1),mul(u,mul(v,w))),3))
    return quad_norm(low)*quad_norm(t)


def leading(n,p):
    e,w=0,1
    while w*p<=n:e,w=e+1,w*p
    return e,w,n//w


def base_bins():
    L=1
    c=[0]*9
    out=[1]
    for b in range(1,3*max(QSET)):
        d=b//gcd(L,b)
        L*=d
        c=[d*v for v in c]
        c[b%9]+=L//b
        D=packet0_cubic(c)
        assert D>0
        if b<=30 or b%577==0:
            assert D==int(G.resultant(Poly.from_list(c[::-1],X)))
        out.append(D)
    return out


def base_support(n,db):
    # Above sqrt(n), one exact folded band integer tests the entire prime interval.
    B=isqrt(n)
    above=[]
    for b in range(1,n//(B+1)+1):
        D=db[b]
        if D==1:continue
        for p in sieve.primerange(max(B+1,n//(b+1)+1),n//b+1):
            if D%p==0:above.append(p)
    odd=[]
    unknown=[]
    even=[]
    for p in sieve.primerange(2,B+1):
        e,w,_=leading(n,p)
        for t in range(1,5):
            m=p**t
            co=[0]*9
            co[0]=w%m
            for k in range(min(t,e+1)):
                d,inc=p**(e-k),p**k
                for u in range(1,n//d+1):
                    if u%p:co[d*u%9]=(co[d*u%9]+inc*pow(u,-1,m))%m
            v=packet0_cubic(co)%m
            if v:
                if t%2==0:odd.append(p)
                elif t>1:even.append(p)
                break
        else:
            unknown.append(p)
    return sorted(odd),sorted(above+unknown),sorted(even)


def binary_geom(z,q,f,p):
    one=Poly(1,X,modulus=p)
    t,zn,pw,h=one,z,one,0*one
    while q:
        if q&1:h,pw=(h+pw*t)%f,pw*zn%f
        t,zn=(t+zn*t)%f,zn*zn%f
        q//=2
    return h


def signs(n,q,p):
    _,_,b=leading(n,p)
    if b==1:return (0,0,0)
    if b==2:
        def S(a,k):return (pow(a,k,p)-1)*pow(a-1,-1,p)%p if a%p!=1 else k%p
        a=-2%p
        w=pow(a,9,p)
        v=[S(a,9),S(w,q),S(pow(w,q,p),q)]
    else:
        f=Poly.from_list([pow(u,-1,p) for u in range(b,0,-1)],X,modulus=p).monic()
        base=G.set_modulus(p)%f
        z=Poly(X**9,X,modulus=p)%f
        low=binary_geom(z,q,f,p)
        one=Poly(1,X,modulus=p)
        t=q
        pw=one
        while t:
            if t&1:pw=pw*z%f
            z=z*z%f;t//=2
        high=binary_geom(pw,q,f,p)
        v=[int(f.resultant(g))%p for g in [base,low,high]]
    if not all(v):
        return None
    return tuple(int(pow(x,(p-1)//2,p)==p-1) for x in v)


def parity(i):
    return i.bit_count()&1


def dual(unknown,target):
    # Solve <x,v>=0 for every nuisance vector and <x,target>=1.
    tab={}
    for v,r in [*( (w,0) for w in unknown ),(target,1)]:
        while v:
            h=v.bit_length()-1
            if h not in tab:
                tab[h]=(v,r)
                break
            w,s=tab[h]
            v^=w;r^=s
        else:
            if r:return None
    x=0
    for h,(v,r) in sorted(tab.items()):
        if parity(v&x)^r:x|=1<<h
    assert all(not parity(x&v) for v in unknown) and parity(x&target)
    return x


def read_lower(binary,q,cache):
    if cache:
        # Inspection mode; normal exact replay does not trust a cached list.
        raw=(Path(cache)/f"packet-{q}.txt").read_text()
    else:raw=check_output([binary,str(q)],text=True)
    out=[[],[]]
    mods=[0,0]
    for line in raw.splitlines():
        t,*v=line.split()
        if t=="counts":
            mods=list(map(int,v))
        else:
            assert t=="candidate"
            j,p,b,d,g=map(int,v)
            assert j in (1,2) and isprime(p) and g>0 and p<=A*q*q
            out[j-1].append(p)
    assert mods[0]>0
    return out,mods


def add_probe(n,q,p,probes):
    if p in probes:return
    s=signs(n,q,p)
    if s is not None:probes[p]=s


def certificate(q,odd0,low):
    n=A*q*q
    probes={}
    active={p for S in low for p in S}|set(odd0)
    # First use both fixed probes if applicable, then keep a small exact
    # deterministic spread over low leading bands.
    for p in [59,227]:
        if p not in active:add_probe(n,q,p,probes)
    for b in [2,3,4,5,6,7,8,9,10,11,12]:
        lo=n//(b+1)+1
        hi=n//b+1
        k=0
        for p in sieve.primerange(lo,hi):
            if p in active:continue
            old=len(probes)
            add_probe(n,q,p,probes)
            if len(probes)>old:k+=1
            if k==(12 if b==2 else 6):break
    def vec(a):
        return sum((pow(a%p,(p-1)//2,p)==p-1)<<i for i,p in enumerate(probes))
    cols=[sum(row[j]<<i for i,row in enumerate(probes.values())) for j in range(3)]
    for p in odd0:cols[0]^=vec(p)
    mis=[[vec(p) for p in S] for S in low]
    excluded={}
    masks=[]
    for m in range(1,8):
        target=0
        unknown=[]
        for j in range(3):
            if m>>j&1:
                target^=cols[j]
                unknown+=mis[j]
        y=dual(unknown,target)
        if y is not None:
            excluded[m]=[p for i,p in enumerate(probes) if y>>i&1]
            masks.append((m,target,unknown,y))
    return excluded,masks


def lean_source(packed):
    lines=["module","","public import Yamamura.Research.PacketRankFamilyDual",
           "","public section","","namespace Yamamura.PacketRankFamilyDual",
           "","set_option maxRecDepth 4000",""]
    for q,masks in packed:
        assert [m for m,_,_,_ in masks]==list(range(1,8))
        lines.append(f"theorem packet_masks_{q} :")
        for j,(_,t,low,y) in enumerate(masks):
            assert max([t,y,*low]) < 2**80
            data=", ".join(map(str,low))
            lines.append(f"    checkMask {t} [{data}] {y} = true" +
                         (" ∧" if j<6 else " := by decide"))
        lines.append("")
    lines.extend(["end Yamamura.PacketRankFamilyDual",""])
    return "\n".join(lines)


def main(binary,cache):
    sieve.extend(A*max(QSET)**2)
    db=base_bins()
    status=[]
    packed=[]
    for q in QSET:
        n=A*q*q
        towers,counts=read_lower(binary,q,cache)
        odd0,unknown0,even0=base_support(n,db)
        low=[unknown0,*towers]
        excluded,masks=certificate(q,odd0,low)
        assert sorted(excluded)==list(range(1,8))
        packed.append((q,masks))
        status.append((q,sorted(excluded)))
        print(q,n,counts,"base-odd",odd0,"base-even",even0,"uncertain",low,
              "excluded",sorted(excluded),"full-probes",excluded.get(7),flush=True)
    print("status",status,flush=True)
    if len(argv)>3:
        if Path(argv[3]).suffix==".lean":
            Path(argv[3]).write_text(lean_source(packed))
        else:
            import json
            Path(argv[3]).write_text(json.dumps(packed)+"\n")


if __name__=="__main__":
    main(argv[1],argv[2] if len(argv)>2 else None)
