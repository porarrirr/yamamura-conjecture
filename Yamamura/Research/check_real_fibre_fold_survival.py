#!/usr/bin/env python3
"""Fold real stationary profiles and replay two original-coefficient anchors."""
from math import prod
from flint import nmod_poly


def chi(v,p):
    assert v%p
    return -1 if pow(v,(p-1)//2,p)==p-1 else 1


def dickson(s,t,p):
    # Returns z**s+z**(-s) when t=z+z**(-1).
    a,b=2,t
    for _ in range(s):
        a,b=b,(t*b-a)%p
    return a%p


def angle(n,p,P,e,b,t,r):
    M=p*p
    w=pow(r,p,M)
    def S(k,m):
        return sum(pow(w,j,m)*pow(j,-1,m) for j in range(1,k+1))%m
    val=(S(b,M)+p*(sum(pow(r,j,p) for j in range(b))*S(p-1,p)
                   +pow(r,b,p)*S(t,p)+(e==1)))%M
    assert val%p==0 and val
    return val//p


def check(s,p,root_lower,roots_upper,want_angles):
    n=s*s
    N=1<<(n.bit_length()-1)
    assert 6*N<4*n<7*N
    e,P=1,p
    while P*p<=n:P*=p;e+=1
    b,t=n//P,n//(P//p)%p
    X=nmod_poly([0,1],p)
    Hb=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
    U=prod((X-r for r in roots_upper),start=nmod_poly([1],p))
    L=X-root_lower
    J=U*L
    assert Hb.gcd(X.pow_mod(n,Hb)-1)==J
    assert Hb.gcd(X.pow_mod(s,Hb)-1)==L
    roots=[root_lower,*roots_upper]
    angles=[angle(n,p,P,e,b,t,r) for r in roots]
    assert angles==want_angles
    x=(root_lower+pow(root_lower,-1,p))%p
    ys=[(r+pow(r,-1,p))%p for r in roots_upper]
    assert all(dickson(s,y,p)==x for y in ys)
    # The real test Y at the lower lift has norm x; each removed
    # upper root contributes its own quadratic character.
    probe=1 if s==5 else 0
    word=chi((x-dickson(s,probe,p))*prod(y-probe for y in ys),p)
    assert s-len(ys)>=4 and word==-1

    c=int(Hb.leading_coefficient())
    B=Hb*pow(c,-1,p)
    K=(X-1)*J*B
    Q,rem=divmod(X.pow_mod(n,K)-1,(X-1)*J)
    assert not rem
    reg=int(B.resultant(Q))*pow(c,n-1-J.degree(),p)%p
    total=reg*prod(angles)%p
    print(f"n={n}, p={p}, folded degree={s-len(ys)}, v_norm={len(roots)}, "
          f"unit={total}, real linear probe={word}")
    return total


def alternating_trace(q,p):
    X=nmod_poly([0,1],p)
    H=nmod_poly([1]*q,p)
    vals=[]
    defects=[]
    for h,e0 in H.factor()[1]:
        a=X%h
        f=h.degree()
        assert (p**f-1)%(q*q)==0
        def vec(inverse):
            V=[nmod_poly([0],p) for _ in range(q)]
            for j in range(q*q+1):
                e,r=divmod((-1 if inverse else 1)*j,q)
                c=pow(j,-1,p) if j else 1
                V[r]=(V[r]+c*a.pow_mod(e%q,h))%h
            return V
        b,hf=vec(False),vec(True)
        g=b.copy()
        for j,v in enumerate(hf):
            e,r=divmod(j+p,q)
            g[r]=(g[r]+a.pow_mod(e%q,h)*v)%h
        M=[[(g[(r-j)%q]*(a if j>r else 1))%h for j in range(q)]+[b[r]]
           for r in range(q)]
        for j in range(q):
            i=next(i for i in range(j,q) if M[i][j])
            M[i],M[j]=M[j],M[i]
            v=M[j][j].pow_mod(p**f-2,h)
            M[j]=[(v*t)%h for t in M[j]]
            for i in range(q):
                if i==j:continue
                z=M[i][j]
                M[i]=[(x-z*y)%h for x,y in zip(M[i],M[j])]
        tr=q*M[0][-1]%h
        assert tr.degree()>0 or int(tr[0])>q
        vals.append(tuple(map(int,tr)))
        U=[row[-1] for row in M]
        defect=q*(U[0]*U[0]-U[0]+a*sum(U[j]*U[q-j] for j in range(1,q)))%h
        assert defect
        defects.append(tuple(map(int,defect)))
    print(f"q={q}, p={p}: all relative-split degree-{q} covering traces fail: {vals}; defects {defects}")
    return vals


if __name__=="__main__":
    check(5,11,9,(),[5])
    assert check(3579,19,7,(17,),[4,18])==4
    alternating_trace(5,43)
    alternating_trace(7,67)
