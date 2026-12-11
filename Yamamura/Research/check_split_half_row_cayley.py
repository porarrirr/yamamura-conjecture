#!/usr/bin/env python3
"""Exact fully split half-row Cayley residues, weighted lifts, and controls."""
from math import isqrt
from time import monotonic
from resource import RUSAGE_SELF, getrusage

from flint import fmpz_mod_poly_ctx, nmod_poly
from sympy import isprime, primerange


def strict_q3(n):
    w=1<<(n.bit_length()-1)
    return 6*w<=4*n<7*w


def qlog(a,p,k=1):
    m=p**(k+1)
    z=pow(a,p-1,m)
    assert z%p==1
    return (z-1)//p


def teich(z,p,k):
    return pow(z,p**(k-1),p**k)


def T(z,m):
    return (1-z)*pow(1+z,-1,m)%m


def base(z,p,k):
    """B from the exact scalar binomial identity at precision p^k."""
    m=p**k
    h=p**(k+1)
    a=(1+z)*pow(2,-1,h)%h
    q=qlog(a,p,k)
    return (1+2*q*pow(1+p*q,-1,m))%m


def L(x,p):
    m=p*p
    v=(1-pow(x,p,m)-pow(1-x,p,m))%m
    assert v%p==0
    return v//p


def harmonic(n,p):
    assert n<p
    a=[1]*(n+1)
    for j in range(2,n+1):
        a[j]=p-(p//j)*a[p%j]%p
    return nmod_poly(a,p)


def lift_polynomial(n,p):
    m=p*p
    return [1]+[pow(j,-1,m) for j in range(1,n+1)]


def value(a,z,m):
    x=0
    for i in reversed(a):
        x=(x*z+i)%m
    return x


def J_even(n,p):
    """J(u)+J(-u)=sum_j H_(2j−1) (u²)^j/j."""
    inv=[0,1]
    for j in range(2,p):
        inv.append(p-(p//j)*inv[p%j]%p)
    hs=0
    c=[0]
    for j in range(1,n+1):
        hs=(hs+inv[2*j-2]+inv[2*j-1])%p
        c.append(hs*inv[j]%p)
    return nmod_poly(c,p)


def analytic(p,z,J):
    """Input a scalar residue z, output the Cayley point and exact two digits."""
    h=p**3
    m=p*p
    a=teich(z,p,3)
    u=T(a,h)
    x=u*u%m
    assert u%p==T(z,p)
    A=base(a,p,2)
    B=base(-a,p,2)
    j1=int(J(x%p))
    j2=int(J(pow(x,-1,p)))
    assert (j1+(x%p)*j2-(L(u,p)**2+L(-u,p)**2)*pow(2,-1,p))%p==0
    v=(A+p*j1)%m
    w=(B+p*j2)%m
    W=(A+x*B+p*((L(u,p)**2+L(-u,p)**2)*pow(2,-1,p)%p))%m
    assert (v+x*w)%m==W
    return x,v,w,W


def blocks(n,p,H):
    """Entire split half-row scalar product and Cayley-affine replay."""
    assert p==2*n+1 and n%2==1
    seen=set()
    product=1
    c=qlog(2,p)
    mark=(2-2*c)%p
    count=0
    roots=[]
    for z in range(2,p-1):
        zi=pow(z,-1,p)
        u=T(z,p)
        x=u*u%p
        A=base(teich(z,p,2),p,1)
        B=base(-teich(z,p,2),p,1)
        C=int(H(z*z%p))
        D=int(H(zi*zi%p))
        assert A==int(H(x)) and B==int(H(pow(x,-1,p)))
        assert ((1+u)*(C-mark)+A+u*B)%p==0
        assert ((1-u)*(D-mark)+A-u*B)%p==0
        assert (1-u*u)*C*D%p==((mark-A)**2-u*u*(mark-B)**2)%p
        if p%8==3:
            assert len({x,pow(x,-1,p),z*z%p,zi*zi%p})==4
        if zi in seen:
            continue
        seen.add(z)
        product=product*A%p
        if not A: roots.append(x)
        count+=1
    assert count==n-1
    S=nmod_poly([1]*n,p)
    assert product==int(S.resultant(H))
    return roots


def full_class(n,p,H=None):
    if H is None: H=harmonic(n,p)
    S=nmod_poly([1]*n,p)
    common=H.gcd(S)
    if common.degree()==0:
        r=int(S.resultant(H))
        assert r
        return (0,r,pow(r,(p-1)//2,p)==p-1,[])
    assert p==2*n+1, "this checker only lifts split zeros"
    roots=[-int(f[0])%p for f,e in common.factor()[1]]
    assert len(roots)==common.degree()
    r=int((S//common).resultant(H));d=0;digits=[]
    assert r
    pol=lift_polynomial(n,p)
    J=J_even(n,p)
    for x in sorted(roots):
        xT=teich(x,p,2)
        assert pow(xT,n,p*p)==1
        v=value(pol,xT,p*p)
        assert v%p==0
        u=pow(x,(p+1)//4,p)
        z=T(u,p)
        xp,vp,wp,W=analytic(p,z,J)
        assert xp%p==x and vp==v
        assert wp==value(pol,pow(xT,-1,p*p),p*p)
        depth=1
        if v==0:
            for k in range(3,7):
                mm=p**k
                v=value([1]+[pow(j,-1,mm) for j in range(1,n+1)],
                        teich(x,p,k),mm)
                if v: break
            assert v
            depth=0
            while v%p==0:
                v//=p
                depth+=1
            r=r*v%p
            digits.append((x,depth,v%p))
        else:
            r=r*(v//p)%p
            digits.append((x,depth,v//p))
        d+=depth
    return d,r,pow(r,(p-1)//2,p)==p-1,digits


def polynomial_transport():
    """Homogenized Cayley identity, checked as a polynomial, not on its values."""
    count=0
    for p in primerange(5,100):
        n=(p-1)//2
        z=nmod_poly([0,1],p)
        a=[pow(j,-1,p) for j in range(1,n+1)]
        left=(1+z)**p
        for j,v in enumerate(a,1):
            left+=v*(1-z)**(2*j)*(1+z)**(p-2*j)
        neglog=nmod_poly([0]+[(-1)**j*pow(j,-1,p) for j in range(1,p)],p)
        assert left==(1+sum(a))*(1+z**p)-2*neglog
        count+=1
    print("homogenized Cayley polynomial identities:",count,flush=True)


def complete_scalar(n,p):
    """Independent product from the one quotient per inverse class."""
    assert p==2*n+1 and isprime(p)
    r=p-1
    factors=[]
    for j in range(2,isqrt(r)+1):
        if r%j:continue
        factors.append(j)
        while r%j==0:r//=j
    if r>1:factors.append(r)
    g=next(j for j in range(2,p) if all(pow(j,(p-1)//q,p)!=1 for q in factors))
    m=p*p
    g=teich(g,p,2)
    assert pow(g,n,m)==m-1 and pow(g,2*n,m)==1
    z=1
    r=1
    for _ in range(1,n):
        z=z*g%m
        r=r*base(z,p,1)%p
    return r


def power_sum(x,n,H):
    """Return X^n and 1+...+X^(n−1) in the small harmonic quotient."""
    if n==0:
        return nmod_poly([1],H.modulus()),nmod_poly([],H.modulus())
    a,b=power_sum(x,n//2,H)
    c=a*a%H
    d=(b+a*b)%H
    if n%2:return c*x%H,(d+c)%H
    return c,d


def twin_failure():
    s=951
    n=s*s
    assert strict_q3(n)
    p,q=2*n-1,2*n+1
    assert all(not any(r%d==0 for d in range(2,isqrt(r)+1)) for r in (p,q))
    qplus=full_class(n,q)
    qminus=full_class(n,p)
    assert qminus==(0,374383,False,[])
    assert qplus==(0,195030,False,[])
    assert pow(486654,2,p)==374383 and pow(442758,2,q)==195030
    assert complete_scalar(n,q)==195030
    # The actual discriminant at 13 is nonsquare nevertheless.
    ell=13
    assert 2*ell**5<=n<3*ell**5 and n%ell
    x=nmod_poly([0,1],ell)
    H=x+x*x*pow(2,-1,ell)
    _,rr=power_sum(x,n,H)
    u=int(rr.resultant(H))*pow(int(H.leading_coefficient()),n-1-rr.degree(),ell)%ell
    assert u==6==(pow(2,n,ell)+1)*pow(3,-1,ell)*pow(2,1-n,ell)%ell
    assert pow(u,(ell-1)//2,ell)==ell-1
    twin_failure_inflation(n,q)
    print("twin failure",n,p,q,"square units",qminus[1],qplus[1],
          "independent actual witness p=13, unit",u,flush=True)


def small():
    count=0
    for p in primerange(7,240):
        if p%4!=3: continue
        n=(p-1)//2
        H=harmonic(n,p)
        blocks(n,p,H)
        J=J_even(n,p)
        m=p*p
        pol=lift_polynomial(n,p)
        for z in range(2,p-1):
            x,v,w,W=analytic(p,z,J)
            xT=teich(x%p,p,2)
            assert v==value(pol,xT,m)
            assert w==value(pol,pow(xT,-1,m),m)
            count+=1
    print("exact residue/weighted/angular comparisons:",count,flush=True)


def stable_inflation_examples():
    """Original-denominator pure beta sanity checks of bound v>a+1."""
    count=0
    for p,m in ((7,3),(11,5),(13,3),(19,9),(7,15)):
        assert m%p
        a,b=0,m
        while b>=p:a,b=a+1,b//p
        k=2
        e=p**k
        M=p**(a+2)
        C=fmpz_mod_poly_ctx(M)
        cyclo=C([int(i%p==0) for i in range(e-p+1)])
        roots=[r for r in range(1,p) if pow(r,m,p)==1]
        assert roots
        for r in roots:
            alpha=teich(r,p,a+2)
            q=[0]*e
            z=1
            for j in range(1,m*e+1):
                z=z*alpha%M
                u,v=j,0
                while u%p==0:u//=p; v+=1
                q[j%e]=(q[j%e]+z*p**(a+k-v)*pow(u,-1,M))%M
            y=pow(alpha,e,M)
            G=0
            for j in range(m,0,-1):
                u,v=j,0
                while u%p==0:u//=p;v+=1
                G=(G*y+p**(a-v)*pow(u,-1,M))%M
            G=G*y%M
            q[0]=(q[0]-G)%M
            diff=C(q)%cyclo
            assert all(int(v)%p**(a+1)==0 for v in diff.coeffs())
            assert int(diff(1))%M==0
            count+=1
    print("original-denominator wild-shell controls:",count,flush=True)


def check_next_shell():
    """Direct beta-polynomial check of corrected tame depth a+2."""
    count=0
    for p,m in ((7,3),(7,15),(11,5),(13,3)):
        a,b=0,m
        while b>=p:a,b=a+1,b//p
        k=3
        e=p**k
        M=p**(a+3)
        C=fmpz_mod_poly_ctx(M)
        cyc=C([int(i%(p**(k-1))==0) for i in range(e-p**(k-1)+1)])
        for r in range(2,p):
            if pow(r,m,p)!=1:continue
            alpha=teich(r,p,a+3)
            coeffs=[0]*e
            power=1
            for j in range(1,m*e+1):
                power=power*alpha%M
                u,v=j,0
                while u%p==0:u//=p;v+=1
                coeffs[j%e]=(coeffs[j%e]+power*p**(a+k-v)*pow(u,-1,M))%M
            y=pow(alpha,e,M)
            w=pow(alpha,e//p,p)
            G=0
            for j in range(m,0,-1):
                u,v=j,0
                while u%p==0:u//=p;v+=1
                G=(G*y+p**(a-v)*pow(u,-1,M))%M
            G=G*y%M
            d=sum(pow(w,j,p)*pow(j,-2,p) for j in range(1,p))%p
            predicted=(G-p**(a+2)*m*pow(y-1,-1,p)*d)%M
            coeffs[0]=(coeffs[0]-predicted)%M
            diff=C(coeffs)%cyc
            assert all(int(c)%p**(a+2)==0 for c in diff.coeffs())
            assert int(diff(1))%M==0
            count+=1
    print("nonidentity depth-a+2 shell comparisons:",count,flush=True)


def actual_boundary_corrections():
    p=11
    for m,a,raw,want in ((85,1,4,2),(475,2,6,0)):
        z=teich(3,p,a+3)
        M=p**(a+3)
        g=0
        for j in range(m,0,-1):
            u,d=j,0
            while u%p==0:u//=p;d+=1
            g=(g*z+p**(a-d)*pow(u,-1,M))%M
        g=g*z%M
        D=sum(pow(3,j,p)*pow(j,-2,p) for j in range(1,p))%p
        correction=(m*pow(2,-1,p)*D)%p
        assert pow(z,m,M)==1 and g==p**(a+2)*raw
        assert (g-p**(a+2)*correction)%M==p**(a+2)*want
    print("boundary actual corrections at 11: m=85 unit 4 -> 2; m=475 digit 6 -> 0",flush=True)


def twin_failure_inflation(n,p):
    H=harmonic(n,p)-1
    assert int(H(1))==713730
    S=nmod_poly([1]*n,p)
    G=S.gcd(H)
    r=1669601
    assert G==nmod_poly([-r,1],p)
    other=int((S//G).resultant(H))
    assert other==929942
    m=p*p
    root=teich(r,p,2)
    assert pow(root,n,m)==1
    digit=(value(lift_polynomial(n,p),root,m)-1)%m
    assert digit==p*992280
    unit=other*(digit//p)%p
    assert unit==188507 and pow(unit,(p-1)//2,p)==p-1
    both=n*p**94
    assert strict_q3(both) and both.bit_length()-1==1973
    assert 2*13**533<=both<3*13**533 and both%12==n%12
    assert (pow(2,both,13)+1)*pow(3,-1,13)*pow(2,1-both,13)%13==6
    print("inflation of the split twin failure:",n,p,"tame root",r,
          "depth-one digit",digit//p,"full normalized unit",unit,flush=True)


def general_split_filter():
    """Actual-value/shifted-section lift at split primes p=kn+1."""
    count=0
    for p in primerange(7,110):
        h=p**3
        m=p*p
        g=next(j for j in range(2,p) if len({pow(j,r,p) for r in range(p-1)})==p-1)
        g=teich(g,p,3)
        for k in range(2,8):
            if (p-1)%k:continue
            n=(p-1)//k
            if n<3:continue
            pol=lift_polynomial(n,p)
            omega=pow(g,n,h)
            for i in range(1,n):
                z=pow(g,i,h)
                x=pow(z,k,m)
                v=value(pol,x,m)
                scalar=1
                projected=0
                w=z
                for _ in range(k):
                    b=1-w
                    q=qlog(b,p,k=2)
                    scalar-=b*q
                    projected+=b*b*(-q+p*q*q*pow(2,-1,m))
                    w=w*omega%h
                xi=pow(x,-1,m)
                shift=k*sum(pow(xi,j,m)*pow(k*j+2,-1,m) for j in range(n))
                assert (v-scalar)%p==0
                assert (v-1+shift-projected)%m==0
                if k==2:
                    assert (shift-x*(value(pol,xi,m)-1))%m==0
                count+=1
    print("general split-row residue and offset lifts:",count,flush=True)


def anchors():
    for n,p in ((441,883),(56169,112339),(103041,206083),(106929,213859)):
        assert strict_q3(n) and isprime(p)
        print(n,p,full_class(n,p),flush=True)


if __name__=="__main__":
    t=monotonic()
    polynomial_transport()
    small()
    general_split_filter()
    stable_inflation_examples()
    check_next_shell()
    actual_boundary_corrections()
    anchors()
    twin_failure()
    print(f"{monotonic()-t:.2f} seconds; {getrusage(RUSAGE_SELF).ru_maxrss} KiB peak RSS")
