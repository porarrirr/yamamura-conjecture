#!/usr/bin/env python3
"""Independent local trace Gram controls for arbitrary-depth ramified compression."""
from math import lcm
from random import Random
from flint import fmpz_mat, fmpz_poly


def vunit(a,p):
    a=int(a)
    assert a
    v=0
    while a%p==0:
        a//=p
        v+=1
    return v,a%p


def neg(a,p):
    s=pow(int(a)%p,(p-1)//2,p)
    assert s in (1,p-1)
    return int(s==p-1)


def invariants(diag,p):
    v=sum(e for e,u in diag)
    c=sum(neg(u,p) for e,u in diag)
    odd=sum(e%2 for e,u in diag)
    h=odd*(odd-1)//2*neg(-1,p)+sum(neg(u,p)*(odd-e%2) for e,u in diag)
    return v%2,c%2,h%2


def ramanujan(k,p,j):
    m=p**(j-1)
    return m*((p if k%(p*m)==0 else 0)-int(k%m==0))


def trace_gram_direct(A,p,j):
    m=p**(j-1); d=m*(p-1)
    c=A.coeffs()
    s=[sum(a*ramanujan(i+k,p,j) for k,a in enumerate(c))
       for i in range(2*d-1)]
    return [[int(s[i+k]) for k in range(d)] for i in range(d)]


def diag_integral(M,p):
    v,_=vunit(fmpz_mat(M).det(),p)
    mod=p**(v+1)
    M=[[c%mod for c in row] for row in M]
    diag=[]; w=0
    while M:
        d=len(M)
        i=next((i for i in range(d) if M[i][i]%p),None)
        if i is None:
            pair=next(((i,k) for i in range(d) for k in range(i) if M[i][k]%p),None)
            if pair is None:
                mod//=p; w+=1
                M=[[v//p for v in row] for row in M]
                continue
            i,k=pair
            for h in range(d):
                M[i][h]=(M[i][h]+M[k][h])%mod
            for h in range(d):
                M[h][i]=(M[h][i]+M[h][k])%mod
        M[0],M[i]=M[i],M[0]
        for row in M:
            row[0],row[i]=row[i],row[0]
        u=M[0][0]
        diag.append((w,u%p))
        inv=pow(u,-1,mod)
        N=[[0]*(d-1) for _ in range(d-1)]
        for i in range(1,d):
            c=M[i][0]*inv%mod
            for k in range(i,d):
                N[i-1][k-1]=N[k-1][i-1]=(M[i][k]-c*M[0][k])%mod
        M=N
    assert sum(e for e,_ in diag)==v
    return diag


def angular(A,p,j):
    m=p**(j-1); d=m*(p-1)
    z=fmpz_poly([1,-1])
    phi=fmpz_poly([int(i%m==0) for i in range(d+1)])
    C=A(z)%phi(z)
    d0, u=min((d*v+i,((-1)**v)*u%p) for i,a in enumerate(C.coeffs()) if a
              for v,u in [vunit(a,p)])
    return d0,u


def compressed(A,p,j):
    d,u=angular(A,p,j)
    d0=p**(j-1)*(p-1)
    c=((p-1)*((-1)**(j-1))*u)%p
    lines=[] if d%2 else [(0,c),(1,-c%p)]
    return lines+[(0,t) for _ in range((d0-len(lines))//2) for t in (1,p-1)]


def check(A,p,j):
    a=angular(A,p,j)
    direct=diag_integral(trace_gram_direct(A,p,j),p)
    assert sum(e for e,_ in direct) == p**(j-1)*(j*p-j-1)+a[0]
    I=invariants(direct,p)
    assert I==invariants(compressed(A,p,j),p)
    d,u=a; E=p**(j-1)*(p-1)
    line_u=(-1)**(j-1)*u
    target=(1-d%2, E//2*neg(-1,p)%2,
            0 if d%2 else (E//2*neg(-1,p)+neg(line_u,p))%2)
    assert I==target
    return a


def harmonic(n,p,j,y):
    L=lcm(*range(1,n+1)); Q=p**j; M=p**10
    c=[0]*Q; c[0]=L%M
    z=1
    for k in range(1,n+1):
        z=z*y%M
        c[k%Q]=(c[k%Q]+(L//k)*z)%M
    return fmpz_poly(c)


def unramified_gram(B,P):
    f=P.degree(); T=fmpz_poly([0,1])
    def trace(C):
        return sum(((C*T**i)%P)[i] for i in range(f))
    return [[int(trace(B*T**(i+j))) for j in range(f)] for i in range(f)]


def kronecker(A,B):
    d=len(A); f=len(B)
    return [[A[i][j]*B[k][l] for j in range(d) for l in range(f)]
            for i in range(d) for k in range(f)]


def blocksum(A,B):
    return [u+[0]*len(B) for u in A]+[[0]*len(A)+v for v in B]


def check_unramified_stacks(rng):
    p=3; t=fmpz_poly([0,1]); lam=1-t
    for P in (fmpz_poly([-2,0,1]),fmpz_poly([-1,-1,0,1])):
        f=P.degree()
        assert all(P(a)%p for a in range(p))  # irreducible in degree 2 or 3
        delta=int(fmpz_mat(unramified_gram(fmpz_poly([1]),P)).det())%p
        assert neg(delta,p)==(f-1)%2
        for _ in range(8):
            gamma=fmpz_poly([rng.randrange(p) for _ in range(f)])
            if gamma.is_zero():gamma=fmpz_poly([1])
            gdet=int(fmpz_mat(unramified_gram(gamma,P)).det())%p
            cg=neg(gdet*delta,p)
            mats=[[],[]]; r=0; ang=0
            for j in (1,2):
                d=rng.randrange(8); A=lam**d*(1+lam)
                B=fmpz_poly([rng.randrange(p) for _ in range(f)])
                if B.is_zero():B=fmpz_poly([1])
                X=trace_gram_direct(A,p,j)
                for k in (0,1):
                    C=B if not k else (B*gamma)%P
                    mats[k]=blocksum(mats[k],kronecker(X,unramified_gram(C,P)))
                if d%2==0:
                    r+=1
                    bdet=int(fmpz_mat(unramified_gram(B,P)).det())%p
                    a=angular(A,p,j)[1]
                    ang+=neg(bdet*delta,p)+f*neg((-1)**(j-1)*a,p)
            I,J=[invariants(diag_integral(M,p),p) for M in mats]
            F=f*r
            q=(F*(F-1)//2*neg(-1,p)+r*(f-1)+ang)%2
            assert I==(F%2,0,q)
            assert J==(F%2,0,(q+r*cg)%2)
    print("16 direct unramified-stack Gram and Hasse ratio controls")


if __name__ == "__main__":
    rng=Random(8722)
    t=fmpz_poly([0,1]); lam=1-t
    for p,j in ((3,1),(3,2),(3,3),(5,1),(5,2),(7,1),(7,2)):
        for k in range(6):
            d=p**(j-1)*(p-1)
            # Includes arbitrary high odd/even depths, and the identity weighting.
            A=lam**(3*d+k)*(rng.randrange(1,p)+lam+t*lam**2)
            assert check(A,p,j)[0]==3*d+k
            assert check(A*lam,p,j)[0]==3*d+k+1
            B=A*(1-2*t)
            depth,unit=check(B,p,j)
            a,b=angular(A,p,j)
            assert (depth,unit)==(a,-b%p)
    print("126 arbitrary-depth weighted full trace Gram checks")
    for p in (3,5,7):
        for s in (2,4,6):
            for _ in range(30):
                agg=[[],[]]; aa=[]; r=0
                for j in range(1,s+1):
                    E=p**(j-1)*(p-1)
                    d=rng.randrange(30); a=rng.randrange(1,p)
                    aa.append(a); r+=int(d%2==0)
                    c=(p-1)*((-1)**(j-1))*a%p
                    for k in (0,1):
                        lines=[] if (d+k)%2 else [(0,c),(1,-c%p)]
                        agg[k]+=lines+[(0,t) for _ in range((E-len(lines))//2)
                                      for t in (1,p-1)]
                one,two=[invariants(D,p) for D in agg]
                assert one[:2]==two[:2]==(r%2,0)
                assert one[2]^two[2]==(r*neg(-1,p)+sum(neg(a,p) for a in aa))%2
    print("270 identity-layer determinant and paired Hasse product controls")
    for p in (3,5,7,11):
        for s in (2,4):
            for l in range(s+1):
                for h in (s,s+1):
                    for scale in range(1,p):
                        d=max(0,h+s-2*l)
                        unit=2%p
                        agg=[[],[]]
                        for j in range(1,s+1):
                            E=p**(j-1)*(p-1)
                            even=j<=l
                            alpha=(-1)**d*unit if even else scale*(-1)**(h+1)
                            c=(p-1)*(-1)**(j-1)*alpha%p
                            for k in (0,1):
                                lines=[(0,c),(1,-c%p)] if even!=bool(k) else []
                                agg[k]+=lines+[(0,t) for _ in range((E-len(lines))//2)
                                              for t in (1,p-1)]
                        one,two=[invariants(D,p) for D in agg]
                        assert one==(l%2,0,l*(neg(unit,p)+d*neg(-1,p))%2)
                        assert two==(l%2,0,(s-l)*(neg(scale,p)+(l+h+1)*neg(-1,p))%2)
    print("352 harmonic-prefix controls for both closed individual signs")
    check_unramified_stacks(rng)
    for n,p,y0 in ((25,5,1),(225,3,1),(225,5,1),(441,7,2)):
        y=pow(y0,p**9,p**10)
        h=n; s=0
        while h%p==0:
            s+=1
            h//=p
        assert pow(y,h,p**10)==1
        for j in range(1,s+1):
            A=harmonic(n,p,j,y)
            a=check(A,p,j)
            b=check(A*(1-y*t),p,j)
            assert b[0]==a[0]+int(y0==1)
            print("actual",n,p,j,y0,a,b)

    # Actual split tame algebra at 111²,37. Compute all low-level branches
    # without producing the dimension-1332 Gram matrix of each wild layer.
    n,p=12321,37
    L=lcm(*range(1,n+1))
    M=p**10
    ys=[pow(a,p**9,M) for a in range(1,p) if pow(a,9,p)==1]
    assert len(ys)==9
    ds=[[],[]]; vt=[0,0]; markers=[]; identity=None
    for y in ys:
        r=0; identity_block=[[],[]]
        assert pow(y,9,M)==1
        if y!=1:
            s=int(sum(harmonic(n,p,1,y).coeffs()))%M
            tame_depth=vunit(s,p)[0]
            for k,z in enumerate((s,s*(1-y)%M)):
                d,u=vunit(z,p)
                vt[k]+=d; ds[k].append((d,u))
        for j in (1,2):
            A=harmonic(n,p,j,y)
            for k,P in enumerate((A,A*(1-y*t))):
                d,u=angular(P,p,j)
                assert d//(p**(j-1)*(p-1))<10
                vt[k]+=d
                D=compressed(P,p,j)
                ds[k]+=D
                if y==1:
                    identity_block[k]+=D
                if k==0:
                    r+=int(d%2==0)
        if y==1:
            identity=invariants(identity_block[0],p)[2]^invariants(identity_block[1],p)[2]
        else:
            markers.append((neg(1-y,p),r,tame_depth))
    I,J=[invariants(D,p) for D in ds]
    assert I[2]^J[2]==(identity+sum(g*(r+vt[0]-d) for g,r,d in markers))%2
    print("actual all tame orbits", n,p,vt,[invariants(D,p) for D in ds])
    assert vt==[1369,1371]
    assert [invariants(D,p) for D in ds]==[(1,0,1),(1,0,1)]

    # Actual beyond-gap non-square-degree controls already isolated in #705.
    for n,p,y0,expected in ((847,11,1,[(31,1),(121,1)]),
                            (10285,11,3,[(30,4),(330,4)])):
        y=pow(y0,p**9,p**10)
        assert pow(y,n//p**2,p**10)==1
        got=[]
        for j in (1,2):
            A=harmonic(n,p,j,y)
            a=angular(A,p,j)
            b=angular(A*(1-y*t),p,j)
            assert b[0]==a[0]+int(y0==1)
            got.append(a)
        assert got==expected
    print("four prior actual beyond-gap layer controls independently reproduced")
