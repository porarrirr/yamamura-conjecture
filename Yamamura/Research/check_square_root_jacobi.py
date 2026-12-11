#!/usr/bin/env python3
"""Full resultant residue in square-root split fibers, over an unfactored ring."""
from math import gcd, lcm, prod
from time import monotonic
from resource import RUSAGE_SELF, getrusage

from flint import fmpz_poly, fmpz_mod_poly_ctx, nmod_poly, fmpz
from sympy import divisors, mobius, primerange, jacobi_symbol, cyclotomic_poly, Symbol, primitive_root, isprime


def strict_q3(n):
    w=1<<(n.bit_length()-1)
    return 6*w<=4*n<7*w


def harmonic_coefficients(n):
    L=lcm(*range(1,n+1))
    return [L]+[L//j for j in range(1,n+1)]


def horner(coeffs,x,m):
    z=0
    for a in reversed(coeffs):
        z=(x*z+a)%m
    return z


def cyclotomic_at(s,r):
    num=den=1
    for d in divisors(s):
        k=int(mobius(s//d))
        if k==1:num*=r**d-1
        if k==-1:den*=r**d-1
    q,rem=divmod(num,den)
    assert not rem
    return q


def row_values(s,coeff,r,M,C,fast=True):
    """All coefficient-strip values at r^j by DFT or direct Horner."""
    power=[1]
    for _ in range(1,s):
        power.append(power[-1]*r%M)
    assert power[-1]*r%M==1
    assert all(gcd(1-power[j],M)==1 for j in range(1,s))
    if not fast:
        return power,[[horner(coeff[i::s],y,M) for i in range(s)] for y in power]
    # Odd-length Bluestein; no divisions in the possibly composite ring.
    e=(s+1)//2
    chirp=[power[e*j*j%s] for j in range(s)]
    anti=C([power[-e*j*j%s] for j in range(s)])
    rows=[[0]*s for _ in range(s)]
    for i in range(s):
        stripe=coeff[i::s]
        if i==0:
            assert len(stripe)==s+1
            stripe[0]=(stripe[0]+stripe.pop())%M
        P=C([u*v%M for u,v in zip(stripe,chirp)])
        U=P*anti
        for j in range(s):
            rows[j][i]=(int(U[j])+int(U[j+s]))*chirp[j]%M
    return power,rows


def fiber_norm(B,C,Y,s,powers,M):
    """Norm over X^s=Y, using the cyclic diagonal action and binary blocks."""
    X=C([0,1])
    F=X**s-Y

    def shift(A,k):
        return C([int(v)*powers[(i*k)%s]%M for i,v in enumerate(A.coeffs())])

    def norm_prefix(k):
        if k==1:return B
        h=k//2
        S=norm_prefix(h)
        T=(S*shift(S,h))%F
        return (T*shift(B,k-1))%F if k%2 else T

    A=norm_prefix(s)
    assert A.degree()<=0
    return int(A[0])


def fold(coefficients,n,M):
    f=[0]*n
    for j,a in enumerate(coefficients):
        f[j%n]=(f[j%n]+a)%M
    return f


def orbit_kernel(n,h,C,data,powers,M):
    """One modular orbit product in X^n=1 handles all relative fibers."""
    assert h==len(powers) and n%h==0 and len(data)==n
    B=C(data)

    def shift(A,k):
        return C([int(v)*powers[(i*k)%h]%M for i,v in enumerate(A.coeffs())])

    def mul(A,B):
        D=A*B
        return D.truncate(n)+D.right_shift(n)

    def norm_prefix(k):
        if k==1:return B
        j=k//2
        S=norm_prefix(j)
        T=mul(S,shift(S,j))
        return mul(T,shift(B,k-1)) if k%2 else T

    R=norm_prefix(h)
    assert all(i%h==0 or v==0 for i,v in enumerate(R.coeffs()))
    return [int(R[i*h]) for i in range(n//h)]


def prime_factors_with_multiplicity(n):
    p=2
    while p*p<=n:
        while n%p==0:
            yield p
            n//=p
        p+=1
    if n>1:yield n


def compressed_kernel(n,h,C,data,powers,M):
    """Descend through prime-order subgroups; compress after each norm."""
    R=data
    for q in prime_factors_with_multiplicity(h):
        rp=powers[::h//q]
        R=orbit_kernel(n,q,C,R,rp,M)
        n//=q
    return R


def resultant_mod(d,s,C,data,powers,M):
    """Res(S_d,A) modulo a probe for s; d divides s²."""
    e=gcd(d,s)
    h=d//e
    assert s%e==s%h==0
    r_h=powers[::s//h]
    r_e=powers[::s//e]
    B=fold(data,d,M)
    kernel=compressed_kernel(d,h,C,B,r_h,M)
    folded=fold(B,h,M)
    low=high=1
    for y in r_h[1:]:
        low=low*horner(folded,y,M)%M
    for y in r_e[1:]:
        high=high*horner(kernel,y,M)%M
    return low,high


def probe_ring(s,t,coeff):
    assert s>1 and s%2 and t>1 and t%8==0 and gcd(s,t)==s
    M=cyclotomic_at(s,-t)
    assert M>1 and M%8==1 and gcd(s,M)==1
    C=fmpz_mod_poly_ctx(M)
    data=[int(a%M) for a in coeff]
    powers=[1]
    for _ in range(1,s):
        powers.append(powers[-1]*(-t)%M)
    assert powers[-1]*(-t)%M==1 and all(gcd(1-y,M)==1 for y in powers[1:])
    return M,C,data,powers


def all_conductors(s,t,coeff):
    """Every actual cyclotomic norm modulo the same sqrt-level probe."""
    M,C,data,powers=probe_ring(s,t,coeff)
    ns=s*s
    ds=divisors(ns)
    values={}
    for d in ds[1:]:
        l,h=resultant_mod(d,s,C,data,powers,M)
        r=l*h%M
        if gcd(r,M)!=1:return M,None
        if d==ns: whole=r
        for e in divisors(d)[1:-1]:
            r=r*pow(values[e],-1,M)%M
        values[d]=r
    assert prod(values.values())%M==whole
    return M,values


def full_mod(s,t,coeff,mode="kernel"):
    """Res(S_(s²), L F_(s²)) mod Phi_s(-t); no factoring, no full norm."""
    n=s*s
    assert s>1 and s%2 and t>1 and t%8==0 and gcd(s,t)==s
    M=cyclotomic_at(s,-t)
    assert M>1 and M%8==1 and gcd(s,M)==1
    C=fmpz_mod_poly_ctx(M)
    data=[int(a%M) for a in coeff]
    r=-t%M
    if mode=="kernel":
        powers=[1]
        for _ in range(1,s):
            powers.append(powers[-1]*r%M)
        assert powers[-1]*r%M==1 and all(gcd(1-y,M)==1 for y in powers[1:])
        low,high=resultant_mod(n,s,C,data,powers,M)
        return M,low,high
    powers,rows=row_values(s,data,r,M,C,mode=="dft")
    lower=1
    for z in powers[1:]:
        lower=lower*horner(rows[0],z,M)%M
    upper=1
    for Y,row in zip(powers[1:],rows[1:]):
        upper=upper*fiber_norm(C(row),C,Y,s,powers,M)%M
    return M,lower,upper


def power_sum(x,n,H):
    if n==0:return nmod_poly([1],H.modulus()),nmod_poly([],H.modulus())
    a,b=power_sum(x,n//2,H)
    c=a*a%H
    d=(b+a*b)%H
    return (c*x%H,(d+c)%H) if n%2 else (c,d)


def small_screen(s):
    """Superset of the positive-depth support at p<=s², by a small harmonic gcd."""
    n=s*s
    seen=[]
    for p in primerange(3,n+1):
        if s%p==0:
            seen.append((p,None))
            continue
        b=n
        while b>=p:b//=p
        if b==1:continue
        if b==2 and p!=3:
            if pow(-2,n,p)==1:
                seen.append((p,1))
            continue
        H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
        X=nmod_poly([0,1],p)
        _,r=power_sum(X,n,H)
        d=H.gcd(r).degree()
        if d>0:seen.append((p,d))
    return seen


def probe(s,t,coeff,mode="kernel"):
    M,L,U=full_mod(s,t,coeff,mode)
    return M,L,U,(int(jacobi_symbol(L,M)),int(jacobi_symbol(U,M)))


def scan(s,limit=25,extra=()):
    start=monotonic()
    coeff=harmonic_coefficients(s*s)
    seen=small_screen(s)
    t0=lcm(8*s,8*prod(p for p,d in seen),*(8*p for p in extra))
    print("screen",s,seen,"base bits",t0.bit_length(),"seconds",round(monotonic()-start,3),flush=True)
    rows={}
    for k in range(1,limit+1):
        t=k*t0
        M,U,V,row=probe(s,t,coeff)
        print("probe",s,k,"t",t,"bits",M.bit_length(),"row",row,"time",round(monotonic()-start,3),flush=True)
        if 0 not in row and row!=(1,1):
            rows.setdefault(row,k)
        if len(rows)>=2:
            print("rank two",s,rows,"mem",getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
            break
    return t0,rows


def add_rank(basis,row):
    while row:
        j=row.bit_length()-1
        if j not in basis:
            basis[j]=row
            return True
        row^=basis[j]
    return False


def scan_rank(s,limit=18,extra=()):
    start=monotonic()
    n=s*s
    coeff=harmonic_coefficients(n)
    seen=small_screen(s)
    t0=lcm(8*s,8*prod(p for p,d in seen),*(8*p for p in extra))
    print("screen all",s,seen,"t0",t0,flush=True)
    print("conductors",divisors(n)[1:],flush=True)
    basis={}
    sig=[]
    for k in range(1,limit+1):
        M,V=all_conductors(s,t0*k,coeff)
        if V is None:continue
        row=[int(jacobi_symbol(v,M)) for v in V.values()]
        if 0 in row:continue
        r=sum((v<0)*(1<<i) for i,v in enumerate(row))
        if add_rank(basis,r):
            sig.append((k,r,row))
            print("independent",s,k,r,row,"bits",M.bit_length(),"rank",len(basis),
                "time",round(monotonic()-start,3),flush=True)
    return t0,sig


def bits(row):
    return sum((r<0)*2**i for i,r in enumerate(row))


def clear_screen(pivots,screen,row,which):
    while screen:
        i=screen.bit_length()-1
        if i not in pivots:
            pivots[i]=(screen,row,which)
            return None
        old,vec,used=pivots[i]
        screen^=old
        row^=vec
        which^=used
    return row,which


def soft_screen_rank(s,limit=50,extra=()):
    """Multiply small-height probes instead of imposing one large CRT modulus."""
    n=s*s
    coeff=harmonic_coefficients(n)
    primes=sorted({p for p,_ in small_screen(s)}|set(extra))
    pivot={}
    basis={}
    found=[]
    start=monotonic()
    print("soft screen",s,primes,"number of factors",len(divisors(n))-1,flush=True)
    for k in range(1,limit+1):
        M,V=all_conductors(s,8*s*k,coeff)
        if V is None:
            print("nonunit",s,k,round(monotonic()-start,3),flush=True)
            continue
        c=[int(jacobi_symbol(M,p)) for p in primes]
        if 0 in c:
            continue
        raw=[int(jacobi_symbol(v,M)) for v in V.values()]
        if 0 in raw:continue
        z=clear_screen(pivot,bits(c),bits(raw),1<<(k-1))
        if z is None:
            print("pivot",s,k,"bits",M.bit_length(),"time",round(monotonic()-start,3),flush=True)
            continue
        row,ws=z
        if add_rank(basis,row):
            support=[j+1 for j in range(ws.bit_length()) if ws>>j&1]
            found.append((support,row))
            print("soft independent",s,k,row,support,"rank",len(basis),
                "time",round(monotonic()-start,3),flush=True)
            if len(basis)==len(V):break
    return primes,found


def replay_soft(s,expected):
    n=s*s
    a=harmonic_coefficients(n)
    small=small_screen(s)
    prime=[p for p,_ in small]
    modes=sorted(set(k for ks,_ in expected for k in ks))
    records={}
    for k in modes:
        M,V=all_conductors(s,8*s*k,a)
        assert V is not None
        c=[int(jacobi_symbol(M,p)) for p in prime]
        data=[int(jacobi_symbol(v,M)) for v in V.values()]
        assert 0 not in c and 0 not in data
        records[k]=bits(c),bits(data),M.bit_length()
    space={}
    for ks,signed in expected:
        mask=r=0
        for k in ks:
            c,d,_=records[k]
            mask^=c
            r^=d
        assert mask==0 and r==signed
        assert add_rank(space,r)
    expected_full=any(r.bit_count()%2 for _,r in expected)
    print(f"soft replay s={s}: {len(space)} independent rows out of "
          f"{len(divisors(n))-1}; {len(modes)} probes, "
          f"max {max(q for _,_,q in records.values())} bits; full={expected_full}",
          flush=True)


E21=[([1,3],130),([2,4],109),([1,2,8],247),([1,9],119),([11],211),
     ([2,5,12],240),([16],181),([1,2,21],8)]
E57=[([1],234),([2,3],103),([4],118),([2,5],8),([6],178),
     ([8],165),([2,9],135),([13],76)]
E111=[([3],230),([1,2,4],94),([1,5],240),([1,7],246),([2,6,8],104),
      ([1,6,9],123),([6,11],239),([1,6,13],73)]


def hard_controls():
    for s,k in ((7,2),(83,4),(113,2)):
        a=harmonic_coefficients(s*s)
        primes=[p for p,_ in small_screen(s)]
        t=k*lcm(8*s,8*prod(primes))
        M,L,U,row=probe(s,t,a)
        assert 0 not in row and row[0]*row[1]==-1
        assert all(M%p==1 for p in primes)
        if s==7:
            assert probe(s,t//2,a)[-1]==(-1,-1)
        print(f"hard screen s={s}: t={t}, bits={M.bit_length()}, row={row}",flush=True)


def nonsplit_controls():
    """Force an actual prime of the probe which does not split the full torsion."""
    count=0
    for s in (7,9,21,57):
        n=s*s
        p=next(p for p in primerange(n+1,6*n) if (p-1)%s==0 and (p-1)%n!=0)
        r=pow(int(primitive_root(p)),(p-1)//s,p)
        t=8*s*((-r)*pow(8*s,-1,p)%p)
        a=harmonic_coefficients(n)
        M,l,h=full_mod(s,t,a)
        B=nmod_poly([c%p for c in a],p)
        assert M%p==0
        assert nmod_poly([1]*n,p).resultant(B)==l*h%p
        count+=1
    print("independent field resultants at nonsplit full-level primes",count,flush=True)


def tiny():
    count=0
    atoms=0
    X=Symbol("X")
    for s in (3,5,7,9,11,15):
        n=s*s
        a=harmonic_coefficients(n)
        full=fmpz_poly([1]*n).resultant(fmpz_poly(a))
        small=fmpz_poly([1]*s).resultant(fmpz_poly(a))
        for k in (1,2,3):
            t=8*s*k
            M,L,U=full_mod(s,t,a)
            assert (M,L,U)==full_mod(s,t,a,"horner")==full_mod(s,t,a,"dft")
            assert L==small%M and L*U%M==full%M
            M,W=all_conductors(s,t,a)
            if gcd(int(full),M)==1:
                assert W is not None
                for d,r in W.items():
                    C=fmpz_poly([int(c) for c in reversed(cyclotomic_poly(d,X,polys=True).all_coeffs())])
                    assert r==C.resultant(fmpz_poly(a))%M
                    atoms+=1
            else:
                assert W is None
            count+=1
    print("independent literal full/lower resultants and direct strips",count,
          "individual factors",atoms,flush=True)


if __name__=="__main__":
    import sys
    start=monotonic()
    if len(sys.argv)==1:
        tiny()
        nonsplit_controls()
        for s,rows in ((21,E21),(57,E57),(111,E111)):
            replay_soft(s,rows)
        hard_controls()
        print(f"total {monotonic()-start:.2f} s; {getrusage(RUSAGE_SELF).ru_maxrss} KiB peak RSS",flush=True)
    elif sys.argv[1:]==["--wide-composite"]:
        import json
        from pathlib import Path
        rows=json.loads(Path(__file__).with_name("square_root_wide_composite.json").read_text())
        assert len(rows)==26
        replay_soft(165,rows)
        print(f"wide composite {monotonic()-start:.2f} s; "
              f"{getrusage(RUSAGE_SELF).ru_maxrss} KiB peak RSS",flush=True)
    else:
        for s in map(int,sys.argv[1:]):
            assert strict_q3(s*s)
            scan(s)
