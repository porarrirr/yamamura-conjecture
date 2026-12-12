#!/usr/bin/env python3
"""Exact Gaussian-period dyadic modes and complete below-degree split pools."""
from flint import fmpz_mat, fmpz_mod_poly_ctx, nmod_poly
from math import prod
from sympy import factorint, primerange
from time import monotonic

# Prime conductor; E degree; primitive root; unramified polynomial exponents;
# Gaussian-period S-unit summands; signed norm; dyadic valuations; S support.
TABLE = (
    (127, 9, 3, (0,1,7), ((0,1),), -32,
     (0,0,1,1,0,2,0,0,1), (2,4,6,7)),
    (151, 5, 6, (0,2,4,5,15), ((0,1),), -128,
     (1,3,2,0,1), (1,4)),
    (331, 11, 3, (0,1,2,3,5,7,11,13,16,17,30), ((0,1),(1,1),(4,1)), 524288,
     (2,4,0,2,1,1,3,3,3,0,0), (1,3,4,5,8,10)),
    (673, 7, 5, (0,3,7,8,10,11,12,17,23,25,48), ((0,1),(3,1)), 65536,
     (3,2,0,1,1,0,9), (1,3)),
    (631, 7, 3, (0,6,11,12,14,15,17,20,45), ((0,1),(1,-1)),
     -1292288, (2,2,0,0,3,3,1), (1,4)),
    (641, 5, 3, (0,1,2,4,5,7,10,11,12,13,18,20,21,22,23,24,25,26,30,33,64),
     ((0,1),), 5120, (1,2,6,1,0), (0,1,2,4)),
    (911, 5, 17, (0,1,4,9,10,12,13,15,16,17,91), ((0,1),(2,-1)),
     58304, (3,0,1,0,2), (0,4)),
    (953, 7, 3, (0,1,4,5,8,9,13,14,15,20,22,26,28,29,30,35,68),
     ((0,1),(2,-1)), 1951744, (3,0,4,0,2,1,1), (2,5)),
)


def v2(n):
    assert n
    return (n & -n).bit_length()-1


def poly_order(x, order, modulus):
    assert pow(x,order,modulus)==1
    assert all(pow(x,order//r,modulus)!=1 for r in factorint(order))


def cosets(q,m,g):
    assert pow(g,q-1,q)==1
    assert all(pow(g,(q-1)//r,q)!=1 for r in factorint(q-1))
    C=[[pow(g,j,q) for j in range(i,q-1,m)] for i in range(m)]
    assert sorted(e for c in C for e in c)==list(range(1,q))
    return C


def norm_period_sum(q,C,inds):
    m=len(C)
    matrix=[]
    for ci in C:
        counts=[0]*q
        for i,sign in inds:
            for u in C[i]:
                for v in ci:
                    counts[(u+v)%q]+=sign
        assert all(len({counts[a] for a in cj})==1 for cj in C)
        # The constant term uses 1 = -(eta_0+...+eta_(m-1)).
        matrix.append([counts[cj[0]]-counts[0] for cj in C])
    return int(fmpz_mat(matrix).det())


def period_residues(q,C,F_support,prec):
    f=F_support[-1]
    F=[int(j in F_support) for j in range(f+1)]
    R2=nmod_poly(F,2)
    t2=nmod_poly([0,1],2)
    assert R2.factor()[1]==[(R2,1)]
    step=(2**f-1)//q
    assert (2**f-1)%q==0 and pow(2,f,q)==1
    assert all(pow(2,f//r,q)!=1 for r in factorint(f))
    poly_order(pow(t2,step,R2),q,R2)
    assert all(pow(2,i,q) in C[0] for i in range(f))
    R=fmpz_mod_poly_ctx(2**prec)
    X=R([0,1]); G=R(F)
    u=2**(prec-1)
    # Teichmuller lift, fixing the starting residue rather than rotating it.
    z=pow(X,step*u*pow(u,-1,q),G)
    assert pow(z,q,G)==1 and z!=1
    pw=[R([1])]
    for _ in range(1,q):
        pw.append(pw[-1]*z%G)
    out=[]
    for S in C:
        b=sum((pw[j] for j in S),R([]))
        assert b.degree()<=0
        out.append(int(b[0]))
    return out


def kernel(q,m,g,F,inds,norm,depths,signal):
    assert q in set(primerange(q,q+1))
    C=cosets(q,m,g)
    assert -1%q in C[0]
    assert norm_period_sum(q,C,inds)==norm
    assert v2(abs(norm))==sum(depths)
    P=12
    eta=period_residues(q,C,F,P)
    gam=[sum(sign*eta[(i+j)%m] for i,sign in inds)%2**P for j in range(m)]
    assert tuple(map(v2,gam))==depths
    cl3=next(j for j,S in enumerate(C) if 3 in S)
    tau=[(eta[j]+eta[(j+cl3)%m])%2 for j in range(m)]
    a=[v%2 for v in depths]
    corr=[sum(tau[j]*a[(j+k)%m] for j in range(m))%2 for k in range(m)]
    assert tuple(j for j,s in enumerate(corr) if s)==signal
    # Independent cyclic polynomial multiplication orientation.
    x=nmod_poly([0,1],2)
    modulus=x**m-1
    S=nmod_poly(a,2)*nmod_poly([tau[(-i)%m] for i in range(m)],2)%modulus
    assert S==nmod_poly(corr,2)
    marked=[]
    fs=[]
    for f,_ in modulus.factor()[1]:
        if f==x+1:
            assert S%f==0
            continue
        if S%f!=0:
            if all(pow(x,m//r,f)!=1 for r in factorint(m)):
                poly_order(x,m,f)
                marked.append(str(f))
                fs.append(f)
    print("faithful",q,m,"norm",norm,"dyadic parity",a,
          "tau",tau,"signal",S,"modes",marked,flush=True)
    assert len(marked)==(2 if q in (631,673,953) else 1)
    return tuple(fs)


def geometric(y,q,A):
    # Independent recurrence; no division by y-1, even when A contains it.
    X=nmod_poly([1],int(A.modulus()))
    out=0*X
    step=y
    series=X
    e=q
    while e:
        if e%2:
            out=(out+X*series)%A
            X=X*step%A
        e//=2
        series=(series+step*series)%A
        step=step*step%A
    return out


KNOWN_HITS={
    641:{3847:((2417,236),),139739:((139737,41366),)},
    953:{1907:((1461,551),(1094,404))},
}


def split_depth_one(n,d,p,z):
    """Modulo p² at the exact lift, independently stream and fold by d."""
    mod=p*p
    assert z!=1 and pow(z,d,p)==1
    lift=(z+p*(-((pow(z,d,mod)-1)//p)*pow(d*pow(z,d-1,p),-1,p)%p))%mod
    assert lift%p==z and pow(lift,d,mod)==1
    e=0
    while p**(e+1)<=n:e+=1
    folded=[0]*d
    folded[0]=p**e%mod
    value=folded[0];x=1
    for i in range(1,n+1):
        u=i;depth=e
        while u%p==0:u//=p;depth-=1
        w=p**depth*pow(u,-1,mod)%mod
        folded[i%d]=(folded[i%d]+w)%mod
        x=x*lift%mod
        value=(value+w*x)%mod
    folded_value=sum(w*pow(lift,i,mod) for i,w in enumerate(folded))%mod
    assert folded_value==value and value%p==0 and value
    return value//p


def above_degree(row,fs):
    q,m,g,F,inds,norm,depths,signal=row
    n=q*q
    M=1<<(n.bit_length()-1)
    assert 6*M<=4*n<7*M
    H=(q-1)//m
    odd=H//(2**v2(H))
    x2=nmod_poly([0,1],2)
    relation=x2**m-1
    total=nmod_poly([],2)
    support=[p for p in factorint(abs(norm)) if p!=2]
    for p in support:
        # q-unit, square residue in the actual push; any other probe
        # exception here is a band-one unit at every projected place.
        if p!=q and pow(p,H,q)==1:
            pp=p
            while pp*p<=n:pp*=p
            assert n//pp==1,(q,p)
    counts=[0,0,0]
    hits=[]
    C=cosets(q,m,g)
    exceptions=KNOWN_HITS.get(q,{})
    for p in primerange(3,n+1):
        if p==q or pow(p,H,q)!=1:
            continue
        counts[0]+=1
        if pow(p,odd,q)!=1:
            continue
        counts[1]+=1
        pp=p
        while pp*p<=n:pp*=p
        D=n//pp
        if D==1:
            continue
        counts[2]+=1
        x=nmod_poly([0,1],p)
        A=nmod_poly([pow(j,-1,p) for j in range(1,D+1)],p)
        G=(pow(x,n,A)-1).gcd(A)
        if G(1)==0:
            G=G//(x-1)
        y=pow(x,q,A)
        G0=(y-1).gcd(A)
        if G0(1)==0:
            G0=G0//(x-1)
        G1=geometric(y,q,A).gcd(A)
        assert G0*G1==G,(q,p,D,G0,G1,G)
        known=exceptions.get(p,())
        assert G==prod((x-r for r,_ in known),start=x-x+1),(q,p,D,G)
        if not known:continue
        hits.append(p)
        assert (p-1)%q==0
        g_p=next(c for c in range(2,p) if all(pow(c,(p-1)//u,p)!=1 for u in factorint(p-1)))
        z0=pow(g_p,(p-1)//q,p)
        eta=[sum(pow(z0,u,p) for u in S)%p for S in C]
        B=[]
        for j in range(m):
            b=sum(sign*eta[(j+i)%m] for i,sign in inds)%p
            assert b
            B.append(int(pow(b,(p-1)//2,p)!=1))
        E={pow(z0,pow(g,i,q),p):i%m for i in range(q-1)}
        X=[0]*m
        for r,w in known:
            assert split_depth_one(n,q,p,r)==w
            X[E[r]]^=1
        if q==953 and p==1907:
            short=x*A
            remove=(x-1)*G
            remainder=pow(x,n,short*remove)-1
            cofactor,err=divmod(remainder,remove)
            assert err.is_zero()
            direct,err=divmod(nmod_poly([1]*n,p),G)
            assert err.is_zero()
            dd=direct.degree()-cofactor.degree()
            scale=pow(int(short.leading_coefficient()),dd,p)*pow(-1,dd*short.degree(),p)
            unit0=int(cofactor.resultant(short))*scale%p
            assert int(cofactor.resultant(short))==1114
            assert int(direct.resultant(short))==unit0==1662
            unit=unit0*prod(w for _,w in known)%p
            assert unit==313 and pow(unit,(p-1)//2,p)==1
            print("same-label pair: exact normalized rational square unit",q,p,unit,flush=True)
        add=nmod_poly(B,2)*nmod_poly([X[-j%m] for j in range(m)],2)%relation
        print("below-degree signed hit",q,p,"labels",X,"column",add,flush=True)
        total=(total+add)%relation
    expected={331:[934,462,250],673:[5432,166,84],631:[4823,2410,1298],
              641:[6939,49,27],911:[13254,6611,3477],953:[10245,1292,675]}
    assert counts==expected[q],(q,counts)
    assert hits==list(exceptions)
    assert all(total%f==0 for f in fs),(q,total)
    eligible=[x for x in range(1,q) if pow(x,odd,q)==1]
    print("above-degree",n,"split, odd order, nonconstant counts",counts,
          "eligible residue count",len(eligible),flush=True)


def composite_127():
    q,r,m=127,5,9
    n=(q*r)**2
    M=1<<(n.bit_length()-1)
    assert 6*M<=4*n<7*M
    C=cosets(q,m,3)
    assert r in C[6] # dies in the full push to the cubic quotient
    x2=nmod_poly([0,1],2);f=x2**6+x2**3+1
    S=((x2**7+x2**6+x2**4+x2**2)*(1+x2**3))%f
    assert S==x2**5+x2**4+x2**3+x2**2+x2
    sums=0*x2
    counts=[0,0,0]
    expected={2287:(355,127,422),15241:(10499,635,7116),
              31751:(28948,3175,12310),146051:(146049,3175,71038)}
    hits=[]
    for p in primerange(3,n+1):
        if p in (q,r) or pow(p,14,q)!=1:continue
        counts[0]+=1
        if pow(p,7,q)!=1:continue
        counts[1]+=1
        pp=p
        while pp*p<=n:pp*=p
        D=n//pp
        if D==1:continue
        counts[2]+=1
        x=nmod_poly([0,1],p)
        A=nmod_poly([pow(j,-1,p) for j in range(1,D+1)],p)
        full=(pow(x,n,A)-1).gcd(A)
        if full.degree()==0:continue
        G=full//(pow(x,25,full)-1).gcd(full)
        if G.degree()==0:continue
        z,d,u=expected[p]
        hits.append(p)
        assert G==x-z
        if full(1)==0:full=full//(x-1)
        assert full==x-z # independently excludes any other rational valuations
        assert pow(z,d,p)==1 and all(pow(z,d//l,p)!=1 for l in factorint(d))
        assert split_depth_one(n,d,p,z)==u
        zq=pow(z,d//q,p)
        a=[sum(pow(zq,w,p) for w in c)%p for c in C]
        assert all(a)
        sums=(sums+nmod_poly([int(pow(y,(p-1)//2,p)!=1) for y in a],2))%f
    assert counts==[3753,1873,1011] and hits==list(expected)
    assert sums==x2**5+x2**4+x2**3+x2**2+1 and (S-sums)%f==x2+1
    print("composite faithful residual",n,counts,"signed above-degree",S-sums,flush=True)


if __name__=="__main__":
    t=monotonic()
    for row in TABLE:
        fs=kernel(*row)
        if row[0] not in (127,151):
            above_degree(row,fs)
    composite_127()
    print("elapsed",round(monotonic()-t,2),flush=True)
