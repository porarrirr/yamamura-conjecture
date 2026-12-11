#!/usr/bin/env python3
"""Constant-free first/second derivative reconstruction for leading support."""
from argparse import ArgumentParser
from hashlib import sha256
from math import gcd, isqrt
from random import Random

from flint import fq_default_ctx, fq_default_poly_ctx, nmod_poly
from sympy import isprime, n_order


def inverse(a, g):
    d,z,_=a.xgcd(g)
    assert d==1 and (a*z)%g==1
    return z%g


def two_jet(b, g):
    """Residue of a prospective K_b/G mod G and mod G^2."""
    p=g.modulus()
    y=nmod_poly([0,1],p)
    gp=g.derivative()
    xi=inverse(y,g)
    yi=inverse(y-1,g)
    gi=inverse(gp,g)
    half=pow(2,-1,p)
    yb=y.pow_mod(b,g)
    S=((yb-1)*yi)%g
    Sp=((b*yb*xi-S)*yi)%g
    v0=(S*xi*gi)%g
    vp=((half*Sp-(gp+half*y*gp.derivative())*v0)*xi*gi)%g
    w=((vp-v0.derivative())*gi)%g
    return v0,v0+g*w


def moved(f, depth, g):
    """f(y+u) modulo u^depth over Fp[y]/G by independent Horner."""
    p=g.modulus()
    y=nmod_poly([0,1],p)
    out=[nmod_poly([],p) for _ in range(depth)]
    for a in reversed(f.coeffs()):
        for j in range(depth-1,0,-1):
            out[j]=(y*out[j]+out[j-1])%g
        out[0]=(y*out[0]+int(a))%g
    return out


def jets(b, g, h):
    """All h canonical cofactor digits using only geometric derivatives."""
    p=g.modulus()
    assert 1<=h<p and 1<=b<p and g.degree()>0
    y=nmod_poly([0,1],p)
    z=nmod_poly([],p)
    xi=inverse(y,g)
    yi=inverse(y-1,g)
    assert g.gcd(g.derivative())==1
    ypow=y.pow_mod(b,g)
    choose=1
    S=[]
    for i in range(h):
        S.append(((choose*ypow-(1 if i==0 else S[-1]))*yi)%g)
        if i+1<h:
            choose=choose*(b-i)*pow(i+1,-1,p)%p
            ypow=(ypow*xi)%g
    gh=moved(g,h+1,g)
    assert gh[0]==0
    xg=[(y*gh[i+1]+gh[i])%g for i in range(h)]
    vi=inverse(xg[0],g)
    t=[]
    for i in range(h):
        v=S[i]*pow(i+1,-1,p)-sum((xg[k]*t[i-k] for k in range(1,i+1)),z)
        t.append((v*vi)%g)
    gp=inverse(gh[1],g)
    V=z
    prod_g=nmod_poly([1],p)
    pow_gpinv=nmod_poly([1],p)
    for i in range(h):
        c=((t[i]-moved(V,i+1,g)[i])*pow_gpinv)%g
        V+=prod_g*c
        prod_g*=g
        pow_gpinv=(pow_gpinv*gp)%g
    assert moved(V,h,g)==t
    return V


def harmonic(b,p):
    return nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)


def exact_control(b,g,h):
    """Check a reconstructed local solution by a direct differential congruence."""
    p=g.modulus()
    y=nmod_poly([0,1],p)
    V=jets(b,g,h)
    S=nmod_poly([1]*b,p)
    assert ((y*g*V).derivative()-S) % g**h ==0
    V0,V1=two_jet(b,g)
    if h==1:
        assert V==V0
    else:
        assert V % (g*g)==V1
    return V


def orbits(q,p,f):
    """Generate all monic Fp-orbit factors of Phi_q and Phi_(q²)."""
    n=q*q
    F=fq_default_ctx(p,f)
    ctx=fq_default_poly_ctx(F)
    z=F.gen()
    for c in range(100):
        root=(z+c)**((p**f-1)//n)
        if root**q!=1:
            break
    else:
        raise AssertionError("No primitive root from the bounded trial.")
    assert root**n==1 and root**q!=1
    y=ctx.gen()
    seen=bytearray(n)
    lower=[];upper=[]
    for a in range(1,n):
        if seen[a]:
            continue
        z=root**a
        t=a
        G=ctx.one()
        for _ in range(f):
            assert not seen[t]
            seen[t]=1
            G *= y-z
            z=z.frobenius()
            t=t*p%n
        assert t==a and G.degree()==f
        cs=[]
        for c in G.coeffs():
            row=list(c.to_list())
            assert not any(row[1:])
            cs.append(row[0])
        g=nmod_poly(cs,p)
        assert g[0]==p-1  # odd residue degree, norm one
        (lower if a%q==0 else upper).append(g)
    assert sum(seen)==n-1
    assert len(lower)*f==q-1 and len(upper)*f==q*(q-1)
    key=lambda g:tuple(map(int,g.coeffs()))
    return sorted(lower,key=key),sorted(upper,key=key)


def direct_gcds(q,p,b):
    H=harmonic(b,p)
    x=nmod_poly([0,1],p)
    return H.gcd(x.pow_mod(q,H)-1).degree(),H.gcd(x.pow_mod(q*q,H)-1).degree()


def admissible(q,p,b,f):
    n=q*q
    d=1<<(n.bit_length()-1)
    assert isprime(q) and isprime(p) and 6*d<=4*n<7*d
    assert p<n<p*p and n//p==b and b>=17 and b>2*f+1 and f%2==1
    assert int(n_order(p,q))==int(n_order(p,q*q))==f


def individual_anchor():
    q,p,b,f=331,4483,24,11
    admissible(q,p,b,f)
    lower,upper=orbits(q,p,f)
    d=b-1-f
    assert f-1 <= d < 2*f-1
    hh={}
    h=sha256()
    for g in upper:
        A,B=two_jet(b,g)
        assert A.degree()<=d<B.degree()
        if not hh:
            assert B==exact_control(b,g,2)
        hh[B.degree()]=hh.get(B.degree(),0)+1
        h.update((str(list(map(int,B.coeffs())))+"\n").encode())
    assert direct_gcds(q,p,b)==(0,0)
    print("single top orbit",q,p,b,len(lower),len(upper),d,hh,h.hexdigest())


def pair_anchor():
    q,p,b,f=457,2069,100,19
    admissible(q,p,b,f)
    lower,upper=orbits(q,p,f)
    d=b-1-2*f
    assert 2*f-1 <= d < 4*f-1
    hh={}
    H=sha256()
    for g in lower:
        for h in upper:
            G=g*h
            A,B=two_jet(b,G)
            assert A.degree()<=d<B.degree()
            if not hh:
                assert B==exact_control(b,G,2)
            hh[B.degree()]=hh.get(B.degree(),0)+1
            H.update((str(list(map(int,B.coeffs())))+"\n").encode())
    assert direct_gcds(q,p,b)==(0,0)
    print("cross pair",q,p,b,len(lower),len(upper),d,hh,H.hexdigest())


def actual_331_upper_witness():
    """Independent exact lift and shortened top-conductor unit check."""
    q,p,z=331,275393,19739
    n=q*q
    assert isprime(q) and p>n and all(p%i for i in range(2,isqrt(p)+1))
    assert pow(z,q,p)==1 and z!=1 and (p-1)%q==0 and (p-1)%n!=0
    mod=p*p
    folded=[0]*q
    folded[0]=1
    for k in range(1,n+1):
        folded[k%q]=(folded[k%q]+pow(k,-1,mod))%mod
    lifts=[]
    for j in range(1,q):
        residue=pow(z,j,p)
        t=pow(residue,p,mod)
        assert pow(t,q,mod)==1
        v=0
        for a in reversed(folded):
            v=(v*t+a)%mod
        if v%p==0:
            lifts.append((residue,t,v))
    assert len(lifts)==1 and lifts[0][0]==z and lifts[0][2]!=0
    # If the upper conductor were active, X^q-y is irreducible over Fp
    # at a primitive q² root, and its constant coordinate would vanish.
    x=nmod_poly([0,1],p)
    Phi=nmod_poly([1]*q,p)
    row=nmod_poly([q]+[pow(k,-1,p) for k in range(1,q+1)],p)
    assert row.gcd(Phi)==1
    print("actual above-degree valuation-one witness",n,p,lifts)


def controls():
    r=Random(20261210)
    tests=success=0
    for p in (11,17,23,31,47,67):
        for b in range(3, min(p,20)):
            H=harmonic(b,p)
            fac=H.factor()[1]
            x=nmod_poly([0,1],p)
            # positive actual root packages from K_b, including repeats in K_b
            good=nmod_poly([1],p)
            for g,e in fac:
                if g.gcd(x*(x-1))==1:
                    good*=g
            if good.degree()>0:
                W,R=divmod(H,good)
                assert R==0
                for k in range(1,5):
                    assert exact_control(b,good,k)==W%good**k
                success+=1
            # also test arbitrary squarefree packages and exact full-degree converse
            y=[a for a in range(2,p)]
            r.shuffle(y)
            g=nmod_poly([1],p)
            for a in y[:r.randint(1,min(4,b-1))]:
                g*=x-a
            for h in (1,2,3):
                exact_control(b,g,h)
                tests+=1
            h=(b-1)//g.degree()+1
            V=exact_control(b,g,h)
            assert (V.degree()<=b-1-g.degree()) == (H%g==0)
    # Degree, leading coefficient and constant coefficient all pass at
    # one jet; this is NOT an actual support package.
    g=nmod_poly([2,5,0,2,1],11)
    V,R=two_jet(8,g)
    assert V==nmod_poly([6,7,9,7],11) and V.degree()==3
    assert g[0]*V[0]==1 and int(V[3])==pow(8,-1,11)
    assert R.degree()==7 and harmonic(8,11)%g==nmod_poly([10,6,1,6],11)
    print("modular depth controls:",tests,"; positive controls:",success)


def main():
    ap=ArgumentParser()
    ap.add_argument("--pairs",action="store_true")
    args=ap.parse_args()
    controls()
    individual_anchor()
    actual_331_upper_witness()
    if args.pairs:
        pair_anchor()


if __name__=="__main__":
    main()
