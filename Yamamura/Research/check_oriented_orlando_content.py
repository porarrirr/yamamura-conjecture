#!/usr/bin/env python3
"""Exact even/odd resultant and forced dyadic valuation of the oriented pencil."""
from fractions import Fraction
from math import comb,gcd,isqrt,lcm
from flint import fmpz_poly
from sympy import primitive_root


def trace_cheb(kmax):
    X=fmpz_poly([0,1])
    t=[fmpz_poly([2]),X]
    u=[fmpz_poly([1]),X]
    for _ in range(2,kmax+1):
        t.append(X*t[-1]-t[-2]);u.append(X*u[-1]-u[-2])
    return t,u


def trace_data(a,q):
    A=a+[0];n=len(a)-1;m=(n+1)//2
    t,u=trace_cheb(m)
    P=fmpz_poly([2*A[m]])
    D=fmpz_poly([])
    for k in range(1,m+1):
        P+=(A[m-k]+A[m+k])*t[k]
        D+=(A[m-k]-A[m+k])*u[k-1]
    out=[]
    d=q
    while d<=n:
        r=(d-1)//2
        c=[0]*d
        stride=d//q
        for j in range(1,q):
            chi=1 if pow(j,(q-1)//2,q)==1 else -1
            c[(j*stride+1)%d]+=chi
            c[(j*stride-1)%d]-=chi
        assert all(c[j]==c[-j%d] for j in range(d))
        V=fmpz_poly([c[0]])+sum((c[j]*t[j] for j in range(1,r+1)),fmpz_poly([]))
        Q=fmpz_poly([1])+sum(t[1:r+1],fmpz_poly([]))
        lower=fmpz_poly([1])+sum(t[1:(stride+1)//2],fmpz_poly([]))
        Q,rest=divmod(Q,lower)
        assert rest==0
        out.append((Q,P%Q,(V*D)%Q))
        d*=q
    return out


def interp(vals):
    r=len(vals)-1
    out=[Fraction(0)]*(r+1)
    b=[Fraction(1)]
    while vals:
        for i,true in enumerate(b):out[i]+=vals[0]*true
        w=len(b);b=[Fraction(0)]+[c/w for c in b]
        for i in range(w):b[i]-=(w-1)*b[i+1]
        vals=[y-x for x,y in zip(vals,vals[1:])]
    assert all(c.denominator==1 for c in out)
    return fmpz_poly([c.numerator for c in out])


def residue(P,v):
    s=Fraction(0)
    for a in reversed(P.coeffs()):s=s*v+int(a)
    return s


def divprimepart(x,p):
    while x%p==0:x//=p
    return x


def vp(x,p):
    k=0
    assert x
    while x%p==0:k+=1;x//=p
    return k


def pair_square(C,q,t):
    X=fmpz_poly([0,1])
    N=C.degree()
    lift=fmpz_poly([])
    z0=X+t;z1=q*t*X-1
    for i,c in enumerate(C.coeffs()):
        lift+=c*z0**i*z1**(N-i)
    diag=2*X-t*(q*X**2-1)
    diagonal=C.resultant(diag)*C[N]**(2-diag.degree())
    num=C.resultant(lift)*C[N]**(N-lift.degree())
    assert diagonal and num%diagonal==0
    v=int(num//diagonal)
    assert v>=0 and isqrt(v)**2==v
    return isqrt(v)


def pencil(a,q):
    n=len(a)-1;N=(n-1)//2;r=N//2
    C=fmpz_poly([1])
    for Q,P,D in trace_data(a,q):
        C*=interp([int(Q.resultant(P+k*D)) for k in range(Q.degree()+1)])
    assert C.degree()==N and C[0]!=0
    h=abs(int(C.content()));C0=[int(c)//h for c in C.coeffs()]
    E=fmpz_poly(C0[::2]);O=fmpz_poly(C0[1::2])
    H=abs(int(E.resultant(O)*E[r]**(r-1-O.degree())))
    assert H
    d0=gcd(n,(2**(n.bit_length()))-1);k=(d0-1)//2
    assert vp(h,2)==k and vp(H,2)==comb(k,2)+comb(N-k,2)
    alpha=residue(E,Fraction(-1,q))
    beta=-residue(O,Fraction(-1,q))/q
    a0,b0=alpha-beta,2*beta
    qfree=gcd(a0.numerator,b0.numerator)
    assert divprimepart(a0.denominator*b0.denominator, q)==1
    qfree=divprimepart(divprimepart(qfree,q),2)
    assert H%qfree==0
    primitive=fmpz_poly(C0)
    samples=[pair_square(primitive,q,t) for t in range(6)]
    assert samples[0]==H and all(s%qfree==0 for s in samples)
    residual=divprimepart(divprimepart(gcd(*samples),q),2)
    return h,H,qfree,residual


def synthetic(a,p,n):
    # Fully split, with one odd depth at each sign in different trace
    # classes. All 2-adic coefficient jets modulo 8 are kept.
    z=pow(int(primitive_root(p)),p*(p-1)//n,p*p)
    assert pow(z,n,p*p)==1 and pow(z,n//7,p)!=1
    exact=[int(a[j]) for j in range(len(a))]
    v=[1]*n
    v[1]=p;v[3]=p
    zvals=[pow(z,j,p*p) for j in range(n)]
    scale=pow(n,-1,p*p)
    residue_a=exact[:n]
    residue_a[0]+=exact[n]
    B=exact[:]
    for j in range(n):
        inv=pow(z,-j,p*p)
        t=scale*sum(v[k]*pow(inv,k,p*p) for k in range(n))%(p*p)
        B[j]+=8*((t-residue_a[j])*pow(8,-1,p*p)%(p*p))
    F=fmpz_poly(B)
    assert all(int(F(zz))%(p*p)==v[j] for j,zz in enumerate(zvals))
    # Direct synchronized pair-content check in the split field.
    labels=[j for j in range(1,n) if pow((j%7 if j%7 else j//7),3,7)==1]
    count=0
    for i,j in enumerate(labels):
        for k in labels[i+1:]:
            count+=min(vp(v[j]*v[k],p),vp(v[-j%n]*v[-k%n],p))
    assert count==1
    return B


def dyadic(n):
    # Direct Laurent coefficient check, including composite n.
    M=1<<(n.bit_length()-1)
    assert 6*M<=4*n<7*M and M>=8
    a=[0]*n
    for j in range(1,n+1):
        u=j;v=M
        while u%2==0:u//=2;v//=2
        a[j%n]=(a[j%n]+v*pow(u,-1,8))%8
    r=M//4
    # Phi on the trace is w^2+w^-2+w^3+w^-3.
    factor={0:1,(2*r)%n:4,(-2*r)%n:4,(3*r)%n:4,(-3*r)%n:4}
    for i in range(n):
        test=sum(c*a[(i-1+2*M-j)%n] for j,c in factor.items())
        assert (test-a[(1-i)%n])%8==0


if __name__=="__main__":
    for n in [25,49,441,841,1681,3249,3481,6241,6561,6889]:dyadic(n)
    n,q=49,7;L=lcm(*range(1,n+1))
    a=[L]+[L//j for j in range(1,n+1)]
    h,H,g,candidates=pencil(a,q)
    assert g==1 and candidates==97 and pow(97,(q-1)//2,q)==q-1
    print("actual n=49",vp(h,2),vp(H,2),g,"sample support",candidates,flush=True)
    p=491
    h,H,g,candidates=pencil(synthetic(a,p,n),q)
    assert g==491 and candidates==97*197*491
    assert vp(g,p)==1 and vp(h,p)==0 and vp(H,p)==1
    print("synthetic split opposite labels",p,vp(g,p),vp(h,p),vp(H,p),flush=True)
