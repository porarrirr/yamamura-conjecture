#!/usr/bin/env python3
"""Exact modular polynomial checks of the cubic relative angular factor."""
from array import array
from collections import Counter
from itertools import product
from math import gcd, isqrt
import sys

from flint import nmod_poly


def prime(p):
    return p > 1 and all(p % q for q in range(2, isqrt(p) + 1))


def inverse_table(n, p):
    a = array("I", [0, 1])
    a.extend(array("I", [0]) * (n - 1))
    for i in range(2, n+1):
        a[i] = p - (p//i)*a[p%i] % p
    return a


def det(a):
    (b,c,d),(e,f,g),(h,i,j)=a
    return b*(f*j-g*i)-c*(e*j-g*h)+d*(e*i-f*h)


def cubic_label_data():
    q,p,g=601,39009709,6
    assert all(prime(i) for i in (q,p))
    delta, tau = (1885497,12850582), (9752427,3250809)
    base=7
    cl={pow(base,j*200,q):j for j in range(3)}
    lab={a:cl[pow(a,200,q)] for a in range(1,q)}
    assert lab[2]==0 and lab[3]==1 and lab[q-1]==0
    cs=[tuple(a for a in lab if lab[a]==j) for j in range(3)]
    assert [len(s) for s in cs]==[200]*3
    T={}
    for i,j in product(range(3),repeat=2):
        c=Counter((a+b)%q for a,b in product(cs[i],cs[j]))
        assert all(len({c[a] for a in C})==1 for C in cs)
        T[i,j]=[c[C[0]]-c[0] for C in cs]
    def mat(v):
        return [[sum(v[i]*T[i,j][k] for i in range(3))
                 for j in range(3)] for k in range(3)]
    def trace(v):
        A=mat(v)
        return sum(A[i][i] for i in range(3))
    assert det([[trace(T[i,j]) for j in range(3)] for i in range(3)])==q*q
    gamma=(-19,9,16)
    assert abs(det(mat(gamma)))==8
    pts=[b for b in product(range(2),repeat=3) if sum(b)%2==1 and
         all((sum(v*a for v,a in zip(u,b))-b[i]*b[j])%2==0 for (i,j),u in T.items())]
    assert sorted(pts)==[(0,0,1),(0,1,0),(1,0,0)]
    places=[next(b for b in pts if sum(gamma[i]*b[(i+j)%3] for i in range(3))%2==0)
            for j in range(3)]
    # The degree has only q and 3 as prime factors, with [3]=1.
    digit=[(b[0]+b[1])%2 for b in places]
    assert digit==[0,1,1] and digit[2]^digit[0]
    w=pow(g,(p-1)//q,p)
    eta=[sum(pow(w,a,p) for a in C)%p for C in cs]
    vs=[sum(z*eta[(i+j)%3] for i,z in enumerate(gamma))%p for j in range(3)]
    lookup={pow(w,a,p):lab[a] for a in range(1,q)}
    ls=[]
    ratio=[]
    for x,d in zip(delta,tau):
        assert d%q==0 and pow(x,d,p)==1
        assert all(pow(x,d//ell,p)!=1 for ell in (3,q))
        j=lookup[pow(x,d//q,p)]
        ls.append(j)
        ratio.append(vs[(j+2)%3]*pow(vs[j],-1,p)%p)
    assert ls==[1,0] and ratio==[17394290,9229227]
    assert [pow(a,(p-1)//2,p) for a in ratio]==[p-1,1]


def relative_norm(n,p,iv):
    assert n%9==0 and gcd(n,p-1)==n//3
    x=nmod_poly([0,1],p)
    k=n//3
    a=k//3
    B=x**(2*a)+x**a+1
    def row(r):
        a0=[(iv[3*j+r]+p-iv[3*(j+2*a)+r])%p for j in range(a)]
        a0.extend((iv[3*j+r]+p-iv[3*(j+a)+r])%p for j in range(a,2*a))
        if r==0:
            a0[0]=(a0[0]+1+iv[n])%p
        return nmod_poly(a0,p)
    A,C,D=[row(r) for r in range(3)]
    def cube(H):
        return ((H*H%B)*H)%B
    U=(cube(A)+cube(C).left_shift(1)+cube(D).left_shift(2)
       -3*(((A*C)%B*D)%B).left_shift(1))%B
    return int(B.resultant(U))


def prime_divisors(x):
    ans=[]
    d=2
    while d*d<=x:
        if x%d==0:
            ans.append(d)
            while x%d==0:
                x//=d
        d+=1
    return ans+([x] if x>1 else [])


def fourier_relative_norm(n,p,iv,g):
    """Independent relative complement using primitive-root Fourier evaluation."""
    assert n%9==0 and gcd(n,p-1)==n//3
    k=n//3
    w=pow(g,(p-1)//k,p)
    assert all(pow(w,k//q,p)!=1 for q in prime_divisors(k))
    half=(k+1)//2
    chirp=array("I",[0])*k
    b=[0]*k
    u,du=1,pow(w,half,p)
    v,dv=1,pow(w,-half,p)
    wr=pow(w,-1,p)
    for j in range(k):
        chirp[j],b[j]=u,v
        u,du=u*du%p,du*w%p
        v,dv=v*dv%p,dv*wr%p
    kernel=nmod_poly(b,p)
    del b

    def transform(r):
        a=[iv[3*j+r]*chirp[j]%p for j in range(k)]
        if r==0:
            a[0]=(a[0]+1+iv[n])%p
        W=nmod_poly(a,p)*kernel
        del a
        values=array("I",[0])*k
        for i in range(k-1):
            values[i]=(int(W[i])+int(W[i+k]))*chirp[i]%p
        values[k-1]=int(W[k-1])*chirp[k-1]%p
        return values

    A,C,D=[transform(r) for r in range(3)]
    U=1
    y=1
    for i in range(k):
        if i%3:
            a,b,c=A[i],C[i],D[i]
            z=(a*a*a+b*b*b*y+c*c*c*y*y-3*a*b*c*y)%p
            U=U*z%p
        y=y*w%p
    return U


def generator(p):
    fs = prime_divisors(p-1)
    return next(g for g in range(2,p) if all(pow(g,(p-1)//q,p)!=1 for q in fs))


def angular_weighted_controls():
    cnt=0
    for p in range(7,65):
        if not prime(p):
            continue
        pp=p*p
        pp3=pp*p
        g=generator(p)
        for r in range(2,p):
            if (p-1)%r:
                continue
            k=(p-1)//r
            om=pow(g,k*pp,pp3)
            roots=[pow(om,i,pp3) for i in range(r)]
            assert pow(om,r,pp3)==1
            for t in range(1,r,2):
                n=t*k
                if n%2==0:
                    continue
                for y in (0,1,2,p-1):
                    x=pow(y,r,pp)
                    value=(1+sum(pow(j,-1,pp)*pow(x,j,pp) for j in range(1,n+1)))%pp
                    result=1
                    for omega in roots:
                        z=omega*y%pp3
                        a=(1-pow(z,p,pp3)-pow(1-z,p,pp3))%pp3
                        assert a%p==0
                        Dz=sum(pow(z,j,p)*pow(j,-2,p) for j in range(1,p))%p
                        D1=sum(pow(1-z,j,p)*pow(j,-2,p) for j in range(1,p))%p
                        result+=sum(pow(z,b*p,pp)*(a//p-p*(D1+b*Dz)) for b in range(t))
                    assert value==result%pp
                    cnt+=1
    return cnt


def small_checks():
    cnt=0
    for n in range(9,500,18):
        p=n+n//3+1
        if not prime(p):
            continue
        iv=inverse_table(n,p)
        x=nmod_poly([0,1],p)
        f=nmod_poly([1]+list(iv[1:]),p)
        co=(x**n-1)//(x**(n//3)-1)
        actual=int(co.resultant(f))
        assert actual==relative_norm(n,p,iv)
        assert actual==fourier_relative_norm(n,p,iv,generator(p))
        cnt+=1
    # Actual Q3 degree, with complete complement comparison.
    n,p=106929,142573
    assert prime(p) and 6*(1<<16)<=4*n<7*(1<<16)
    iv=inverse_table(n,p)
    x=nmod_poly([0,1],p)
    f=nmod_poly([1]+list(iv[1:]),p)
    co=(x**n-1)//(x**(n//3)-1)
    assert int(co.resultant(f))==relative_norm(n,p,iv)==fourier_relative_norm(n,p,iv,generator(p))
    for n,p,split,outside in [(13689,18253,13570,7605),
                                (110889,147853,113215,4663)]:
        assert q3(n) and prime(p) and p==n+n//3+1
        iv=inverse_table(n,p)
        x=nmod_poly([0,1],p)
        f=nmod_poly([1]+list(iv[1:]),p)
        assert int(((x**(n//3)-1)//(x-1)).resultant(f))==split
        assert relative_norm(n,p,iv)==outside
        assert pow(outside,(p-1)//2,p)==p-1
    cubic_label_data()
    print(f"exact direct-vs-relative norm controls {cnt+3}; q=601 dyadic and split signs PASS")


def lift_evaluate(n,p,xs,iv):
    x,y=xs
    a=b=0
    m=p*p
    for j in range(n,0,-1):
        v=iv[j]
        u=v*(2-j*v)%m  # one Newton step from the mod-p inverse
        a=(a*x+u)%m
        b=(b*y+u)%m
    return [(a*x+1)%m,(b*y+1)%m]


def large():
    n,p=29257281,39009709
    ys=(1885497,12850582)
    assert n==5409**2 and prime(p) and q3(n)
    iv=inverse_table(n,p)
    expected=[2296090*p,36455744*p]
    assert lift_evaluate(n,p,ys,iv)==expected
    r=relative_norm(n,p,iv) if "--resultant" in sys.argv else fourier_relative_norm(n,p,iv,6)
    print("nonsplit resultant:",r,"Euler:",pow(r,(p-1)//2,p),flush=True)
    assert r==14399426 and pow(r,(p-1)//2,p)==1
    U=r*15285247%p   # split complement and both stationary digits from C++ replay
    assert U==36404745 and pow(U,(p-1)//2,p)==p-1
    print("total resultant unit:",U,"Euler:",pow(U,(p-1)//2,p))


def q3(n):
    M=1<<(n.bit_length()-1)
    return 6*M<=4*n<7*M


if __name__=="__main__":
    small_checks()
    print("weighted modulo-p^2 harmonic controls",angular_weighted_controls())
    if "--large" in sys.argv:
        large()
