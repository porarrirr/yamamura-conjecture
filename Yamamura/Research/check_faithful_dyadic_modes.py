#!/usr/bin/env python3
"""Exact Gaussian-period dyadic modes and complete below-degree split pools."""
from flint import fmpz_mat, fmpz_mod_poly_ctx, nmod_poly
from sympy import factorint, primerange
from time import monotonic

# Prime conductor; E degree; primitive root; unramified polynomial exponents;
# Gaussian-period S-unit summands; signed norm; dyadic valuations; S support.
TABLE = (
    (127, 9, 3, (0,1,7), (0,), -32,
     (0,0,1,1,0,2,0,0,1), (2,4,6,7)),
    (151, 5, 6, (0,2,4,5,15), (0,), -128,
     (1,3,2,0,1), (1,4)),
    (331, 11, 3, (0,1,2,3,5,7,11,13,16,17,30), (0,1,4), 524288,
     (2,4,0,2,1,1,3,3,3,0,0), (1,3,4,5,8,10)),
    (673, 7, 5, (0,3,7,8,10,11,12,17,23,25,48), (0,3), 65536,
     (3,2,0,1,1,0,9), (1,3)),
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
        for i in inds:
            for u in C[i]:
                for v in ci:
                    counts[(u+v)%q]+=1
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
    assert abs(norm)==2**sum(depths)
    P=12
    eta=period_residues(q,C,F,P)
    gam=[sum(eta[(i+j)%m] for i in inds)%2**P for j in range(m)]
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
    for f,_ in modulus.factor()[1]:
        if f==x+1:
            assert S%f==0
            continue
        if S%f!=0:
            if all(pow(x,m//r,f)!=1 for r in factorint(m)):
                poly_order(x,m,f)
                marked.append(str(f))
    print("faithful",q,m,"norm",norm,"dyadic parity",a,
          "tau",tau,"signal",S,"modes",marked,flush=True)
    assert len(marked)==(2 if q==673 else 1)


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


def above_degree(q,m):
    n=q*q
    M=1<<(n.bit_length()-1)
    assert 6*M<=4*n<7*M
    H=(q-1)//m
    odd=H//(2**v2(H))
    counts=[0,0,0]
    for p in primerange(3,n+1):
        if p==q or pow(p,H,q)!=1:
            continue
        counts[0]+=1
        if pow(p,odd,q)!=1:
            continue
        counts[1]+=1
        pp=p
        while pp*p<=n:
            pp*=p
        D=n//pp
        if D==1:
            continue
        counts[2]+=1
        x=nmod_poly([0,1],p)
        A=nmod_poly([pow(j,-1,p) for j in range(1,D+1)],p)
        G=(pow(x,n,A)-1).gcd(A)
        if G(1)==0:
            G=G//(x-1)
        assert G.degree()==0,(q,p,D,G)
        y=pow(x,q,A)
        G0=(y-1).gcd(A)
        if G0(1)==0:
            G0=G0//(x-1)
        G1=geometric(y,q,A).gcd(A)
        assert G0.degree()==G1.degree()==0,(q,p,D,G0,G1)
    expected={331:[934,462,250],673:[5432,166,84]}
    assert counts==expected[q],(q,counts)
    eligible=[x for x in range(1,q) if pow(x,odd,q)==1]
    print("above-degree",n,"split, odd order, nonconstant counts",counts,
          "eligible residues",eligible,flush=True)


if __name__=="__main__":
    t=monotonic()
    for row in TABLE:
        kernel(*row)
    for q,m in ((331,11),(673,7)):
        above_degree(q,m)
    print("elapsed",round(monotonic()-t,2),flush=True)
