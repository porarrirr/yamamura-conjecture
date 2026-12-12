"""An exact bundled norm/first jet for all 9th-root lifts of a coprime conductor."""
from math import lcm
from flint import fmpz_poly as Z

def nine_sections(n,m,low):
    assert n%(9*m)==0 and m%3
    L=lcm(*range(1,n+1))
    rows=[[0]*m for _ in range(9)]
    rows[0][0]=L
    for j in range(1,n+1):
        rows[j%9][(j//9)%m]+=L//j
    return [low.reduce(Z(a)) for a in rows]

def nine_relative(low,sections):
    """Return N(A), [t]N(A+t) in the base with X^9=Y."""
    zero=Z([0])
    def mul(a,b):
        return low.reduce_cyclic(low.conv(a,b))
    def y(a):
        return low.reduce(a.left_shift(1))
    def add(a,b):
        return tuple(low.reduce(x+z) for x,z in zip(a,b,strict=True))
    def scale(c,a):
        return tuple(c*x for x in a)
    def t(a):
        return y(a[2]),a[0],a[1]
    def m3(a,b):
        c=[zero]*3
        for i,x in enumerate(a):
            for j,z in enumerate(b):
                iz=i+j
                xz=mul(x,z)
                k=iz%3
                c[k]+=xz if iz<3 else y(xz)
        return tuple(low.reduce(x) for x in c)
    u,v,w=(tuple(sections[i+3*j] for j in range(3)) for i in range(3))
    u2=m3(u,u)
    tvw=t(m3(v,w))
    first=add(m3(u,add(u2,scale(-3,tvw))),
              add(t(m3(m3(v,v),v)),t(t(m3(m3(w,w),w)))))
    dfirst=scale(3,add(u2,scale(-1,tvw)))
    r,s,h=first
    rp,sp,hp=dfirst
    r2=mul(r,r); s2=mul(s,s); h2=mul(h,h)
    yrh=y(mul(s,h))
    value=low.reduce(mul(r,r2-3*yrh)+y(mul(s,s2))+y(y(mul(h,h2))))
    jet=3*low.reduce(mul(r2-yrh,rp)+y(mul(s2-mul(r,h),sp))
                     +y(mul(y(h2)-mul(r,s),hp)))
    return value,jet

def merge(p,q):
    w,j=p
    v,k=q
    return w*v,j*v+w*k

def remove(p,q):
    """Remove a certified integral subbundle q, with exact division checks."""
    w,j=p
    v,k=q
    assert v != 0
    z,a=divmod(w,v)
    h,b=divmod(j-k*z,v)
    assert a==0 and b==0
    return z,h

def helper(p):
    from hashlib import sha256
    from importlib.util import module_from_spec, spec_from_file_location
    assert sha256(p.read_bytes()).hexdigest()=="a56dd8411cdaba0c82a69e3318b3046452f687f100766a3a65b7b9ebf63344e8"
    mod=spec_from_file_location("pinned_tensor_shell",p)
    module=module_from_spec(mod)
    mod.loader.exec_module(module)
    return module


def small(mod):
    from sympy import Poly, Symbol, cyclotomic_poly
    from random import Random
    rng=Random(20261212)
    x=Symbol("x")
    for m in (5,7,11,25,35,49):
        n=9*m
        phi=Poly(cyclotomic_poly(m,x),x)
        shell=Poly(cyclotomic_poly(m,x).subs(x,x**9),x)
        assert shell==phi*Poly(cyclotomic_poly(3*m,x),x)*Poly(cyclotomic_poly(9*m,x),x)
        low=mod.tensor(m)
        d=(m,3*m,9*m)
        rows=nine_sections(n,m,low)
        actual=mod.norm(m,nine_relative(low,rows))
        p=[mod.norm(f,(mod.harmonic(n,f),Z([1]))) for f in d]
        assert actual==merge(merge(*p[:2]),p[2])
        assert remove(actual,merge(*p[:2]))==p[2]
        for _ in range(8):
            # Same original coordinates in each packet; include degrees beyond shell.
            coeff=[rng.randrange(-40,41) for _ in range(11*m)]
            folded=[[0]*m for _ in range(9)]
            for k,a in enumerate(coeff):
                folded[k%9][(k//9)%m]+=a
            package=mod.norm(m,nine_relative(low,[low.reduce(Z(row)) for row in folded]))
            p=[mod.norm(f,(Z(coeff),Z([1]))) for f in d]
            assert package==merge(merge(*p[:2]),p[2]),m
            if p[0][0]*p[1][0]:
                assert remove(package,merge(*p[:2]))==p[2]
    print("48 arbitrary and six actual exact shell comparisons",flush=True)


def independent_controls(n,m,value):
    """Direct finite-field resultant and inverse-trace on the unfactored shell."""
    from flint import nmod_poly
    from sympy import Poly, Symbol, cyclotomic_poly, divisors, mobius
    x=Symbol("x")
    c=list(reversed(Poly(cyclotomic_poly(m,x),x).all_coeffs()))
    c9=[0]*(9*(len(c)-1)+1)
    for i,a in enumerate(c):
        c9[9*i]=int(a)
    trace=[0]*m
    for d in map(int,divisors(m)):
        a=9*d*int(mobius(m//d))
        for i in range(0,m,d):
            trace[i]+=a
    L=lcm(*range(1,n+1))
    checked=0
    for p in (998244353,1000000007,1000000009):
        assert p>n
        inv=[0,1]+[0]*(n-1)
        for i in range(2,n+1):
            inv[i]=-(p//i)*inv[p%i]%p
        a=[0]*(9*m); ell=L%p; a[0]=ell
        for i in range(1,n+1):
            a[i%(9*m)]=(a[i%(9*m)]+ell*inv[i])%p
        P=nmod_poly(c9,p); A=nmod_poly(a,p)
        w=int(P.resultant(A))
        assert value[0]%p==w
        if w:
            g,B,_=A.xgcd(P)
            assert g==nmod_poly([1],p)
            invtrace=sum(int(b)*trace[(i//9)%m] for i,b in enumerate(B%P) if i%9==0)
            assert value[1]%p==(w*invtrace)%p
            checked+=1
    assert checked>=2
    return checked


def actual231(mod,m,records,checkpoints):
    from time import monotonic
    n=231**2
    assert m%3 and n%(9*m)==0
    low=mod.tensor(m)
    t=monotonic()
    if checkpoints is None:
        stage=nine_relative(low,nine_sections(n,m,low))
        w,j=mod.norm(m,stage,trace=True)
    else:
        checkpoints.mkdir(parents=True,exist_ok=True)
        path=checkpoints/f"shell-{n}-{m}.tensor"
        if path.exists():
            d,stage=mod.read_record(path)
            assert 1<=d<=m and m%d==0 and len(stage)==2
        else:
            d=m
            stage=nine_relative(low,nine_sections(n,m,low))
            mod.write_record(path,d,stage)
        w,j=mod.resume_norm(d,stage,path)
    assert independent_controls(n,m,(w,j))>=2
    print("shell norm/jet",m,[(z.bit_length(),mod.digest(z)) for z in (w,j)],
          "internal prime-to-2n gcd",mod.good_part(w.gcd(j),2*n),
          "elapsed",round(monotonic()-t,3),flush=True)
    if records is not None:
        got=[]
        for d in (m,3*m,9*m):
            p=records/f"packet-{d}.tensor"
            if not p.exists():
                continue
            e,v=mod.read_record(p)
            assert e==d and len(v)>=2 and all(x.degree()<=0 for x in v[:2])
            exact=tuple(x[0] for x in v[:2])
            assert mod.modular_packet_controls(n,d,exact)>=2
            got.append((d,exact))
        known=(1,0)
        for _,dat in got:
            known=merge(known,dat)
        rest=remove((w,j),known)
        if len(got)==3:
            assert rest==(1,0)
        print("removed verified records", [d for d,_ in got],
              "residual prime-to-2n gcd",mod.good_part(rest[0].gcd(rest[1]),2*n),
              "elapsed",round(monotonic()-t,3),flush=True)


if __name__=="__main__":
    from argparse import ArgumentParser
    from pathlib import Path
    p=ArgumentParser(__doc__)
    p.add_argument("helper",type=Path)
    p.add_argument("--231-shell",dest="shell",type=int)
    p.add_argument("--records",type=Path)
    p.add_argument("--shell-checkpoints",type=Path)
    opt=p.parse_args()
    mod=helper(opt.helper)
    small(mod)
    if opt.shell:
        actual231(mod,opt.shell,opt.records,opt.shell_checkpoints)
