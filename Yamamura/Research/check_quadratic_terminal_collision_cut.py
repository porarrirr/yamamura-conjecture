#!/usr/bin/env python3
"""Extract three cyclic coefficients to certify a quadratic norm pencil."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import islice
from math import isqrt,lcm,prod
from pathlib import Path
from struct import unpack
from time import monotonic

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import primitive_root

from check_q79_relative_base import Packet, folded, relative_constant_channel


def cyclic_coefficient(p,q,r,n):
    # Sparse final output: only pairs whose degrees sum to r modulo n.
    s=fmpz(0)
    Q=q.coeffs()
    for i,a in enumerate(p):
        j=(r-i)%n
        if a and j<len(Q) and Q[j]:
            s+=a*Q[j]
    return s


def direct_coord(z,g):
    u,v,w=z[0],z[1],z[g]
    return u-w,v-w


def terminal(q,pair):
    """Return coordinates of the norm and first jet down to Q(sqrt(q*))."""
    env=Packet(q)
    g=int(primitive_root(q))
    h=(q-1)//2
    a=pow(g,2,q)
    if h==1:
        return tuple(direct_coord(p,g) for p in pair)
    k=h//2
    left=env.orbit(pair,a,k)
    right=env.mul(left,env.translate(pair,pow(a,k,q))) if h%2 else left
    right=env.translate(right,pow(a,k,q))
    p,b=left
    Q,d=right
    c=tuple(cyclic_coefficient(p,Q,r,q) for r in (0,1,g))
    j=tuple(cyclic_coefficient(p,d,r,q)+cyclic_coefficient(b,Q,r,q)
            for r in (0,1,g))
    return (c[0]-c[2],c[1]-c[2]),(j[0]-j[2],j[1]-j[2])


def norm_jet(q,pair):
    (a,b),(c,d)=pair
    k=(1-((-1)**((q-1)//2))*q)//4
    W=a*a-a*b+k*b*b
    J=2*a*c-a*d-b*c+2*k*b*d
    return W,J


def content_cuts(q,L,U):
    a,b=L
    c,d=U
    g0=a.gcd(b)
    g1=c.gcd(d)
    a,b,c,d=a//g0,b//g0,c//g1,d//g1
    k=(1-((-1)**((q-1)//2))*q)//4
    W=a*a-a*b+k*b*b
    V=c*c-c*d+k*d*d
    G=W.gcd(V)
    assert G%q  # At all actual packets in the prime-power degree case.
    A=a*d-b*c
    B=a*d+b*c-b*d
    S,O=G.gcd(A),G.gcd(B)
    assert S*O==G and S.gcd(O)==1
    prod=(a*c-k*b*d,a*d+b*c-b*d)
    swap=(a*(c-d)+k*b*d,-a*d+b*(c-d)+b*d)
    assert prod[0].gcd(prod[1])==O and swap[0].gcd(swap[1])==S
    return g0,g1,S,O


def verify_crt_content():
    from sympy.ntheory.modular import crt
    p,r=11,19
    mod1,mod2=p**7,r**7
    def root(prime,power):
        x=next(t for t in range(prime) if (t*t+t-1)%prime==0)
        for i in range(1,power):
            P=prime**i
            e=-((x*x+x-1)//P)*pow(2*x+1,-1,prime)%prime
            x+=e*P
        assert (x*x+x-1)%prime**power==0
        return x
    X,Y=root(p,7),root(r,7)
    a=fmpz(int(crt([mod1,mod2],[-X+p**3,-Y+r])[0]))
    c=fmpz(int(crt([mod1,mod2],[-X+p**5,1+Y+r**3])[0]))
    g0,g1,S,O=content_cuts(5,(a,fmpz(1)),(c,fmpz(1)))
    assert g0==g1==1
    assert S%p**3==0 and S%p**4!=0 and S%r!=0
    assert O%r==0 and O%r**2!=0 and O%p!=0
    print("exact same/opposite content CRT control",S,O,flush=True)


def verify_controls():
    for q in (3,5,7,11,13,19,29,41):
        P=Packet(q)
        g=int(primitive_root(q))
        for salt in (0,2,5):
            A=fmpz_poly([(-1)**i*(i*i+salt*i+1) for i in range(q-1)])
            B=fmpz_poly([i*((i+salt)%3)-salt for i in range(q-1)])
            pair=(A,B)
            out=terminal(q,pair)
            U,V=P.orbit(pair,pow(g,2,q),(q-1)//2)
            assert out==(direct_coord(U,g),direct_coord(V,g))
            W,J=P.mul((U,V),P.translate((U,V),g))
            assert W.degree()<=0 and J.degree()<=0
            assert norm_jet(q,out)==(W[0],J[0])
    print("24 independent terminal pencil controls passed",flush=True)


def product_poly(polys):
    polys=list(polys)
    while len(polys)>1:
        Z=[polys[i]*polys[i+1] for i in range(0,len(polys)-1,2)]
        if len(polys)%2:Z.append(polys[-1])
        polys=Z
    return polys[0]


def actual_orientation(q,E,p,alpha,beta,e,t,expected,opposite):
    n=q**E
    P=p**e
    assert P<=n<p*P
    lead=n//P
    assert n//(P//p)%p==t
    dyadic=1<<(n.bit_length()-1)
    assert 6*dyadic<4*n<7*dyadic
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,lead+1)],p)
    g=H.gcd(X.pow_mod(q*q,H)-1)
    assert g==(X-alpha)*(X-beta)
    mod=p*p
    def digit(r):
        z=pow(r,p,mod)
        assert pow(z,q*q,mod)==1
        t0=pow(p,e-1,q*q)
        w=0
        for i in range(1,p*lead+t+1):
            c=pow(i//p,-1,mod) if i%p==0 else p*pow(i,-1,mod)
            w=(w+c*pow(z,i*t0,mod))%mod
        assert w and w%p==0
        return w//p
    assert (digit(alpha),digit(beta))==expected
    classes=[[pow(alpha,x,p) for x in range(1,q) if pow(x,(q-1)//2,q)==eps]
             for eps in (1,q-1)]
    polys=[product_poly(X-y for y in xs) for xs in classes]
    t0=(sum(classes[0])-sum(classes[1]))%p
    eta=(t0-1)*pow(2,-1,p)%p
    L0,L1=[int(F.resultant(H)) for F in polys]
    U0,U1=[int(F(X**q).resultant(H)) for F in polys]
    assert L0==0 and L1
    assert (U0!=0 and U1==0) if opposite else (U0==0 and U1!=0)
    def coord(u,v):
        b=(u-v)*pow(t0,-1,p)%p
        return (u-b*eta)%p,b
    a,b=coord(L0,L1)
    c,d=coord(U0,U1)
    A=(a*d-b*c)%p
    B=(a*d+b*c-b*d)%p
    assert (A!=0 and B==0) if opposite else (A==0 and B!=0)
    print("packet contact orientation",q,E,p,(a,b,c,d),(A,B),flush=True)


def verify_actual_orientations():
    actual_orientation(37,57634,5477,375,3695,24175,1979,(3046,3677),False)
    actual_orientation(5,46298,1051,671,254,10709,360,(718,953),True)


def verify_quartic_boundary():
    # Arbitrary integral cyclotomic weights, not harmonic values.
    Phi=fmpz_poly([1]*5)
    X=fmpz_poly([0,1])
    L=fmpz_poly([2075,5867,1096,4553])
    U=fmpz_poly([2192,731,2922,1461])
    conjugate=lambda P: P(X**4)%Phi
    tau=lambda P: P(X**2)%Phi
    t=1+2*(X+X**4)
    def probe(C):
        z=C-conjugate(C)
        r=(t*z*tau(z))%Phi
        assert r.degree()==0
        return int(r[0])
    p=19
    def valunit(n):
        e=0
        while n%p==0:
            n//=p
            e+=1
        return e,n%p
    d=valunit(int(Phi.resultant(L)*Phi.resultant(U)))
    R=valunit(probe((L*U)%Phi))
    S=valunit(probe((L*conjugate(U))%Phi))
    assert valunit(int(Phi.resultant(U)))==(0,1)
    assert (d,R,S)==((2,18),(1,9),(2,7))
    assert pow(d[1],(p-1)//2,p)==p-1
    print("synthetic quartic boundary",d,R,S,flush=True)


def primes_to(n):
    flags=bytearray(b'\1')*(n+1)
    flags[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if flags[p]:
            flags[p*p::p]=b'\0'*((n-p*p)//p+1)
    return (i for i,b in enumerate(flags) if b)


def q83_low_contacts():
    q,n=83,6889
    L=lcm(*range(1,n+1))
    rows={}
    tags={}
    for p in primes_to(n):
        if p in (2,q):
            continue
        P=p
        e=1
        while P*p<=n:
            P*=p
            e+=1
        base=n//P
        X=nmod_poly([0,1],p)
        H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,base+1)],p)
        g=H.gcd(X.pow_mod(n,H)-1)
        if not g(1):
            g=g//(X-1)
        if g.degree()==0:
            continue
        assert g.degree()==1
        r=(-int(g[0]))%p
        assert r!=1 and pow(r,q,p)==1
        mod=p*p
        z=pow(r,p,mod)
        assert pow(z,q,mod)==1
        w=P
        for i in range(1,n+1):
            d=1
            while i%(d*p)==0:d*=p
            w=(w+P//d*pow(i//d,-1,mod)*pow(z,i,mod))%mod
        assert w and w%p==0
        K=(X-1)*g
        Q,rem=divmod(X.pow_mod(n,H*K)-1,K)
        assert rem.is_zero() and Q.gcd(H).degree()==0
        extra=n-2-Q.degree()
        regular=int(Q.resultant(H))*pow(int(H.leading_coefficient()),extra,p)*pow(-1,extra*H.degree(),p)%p
        full=regular*(w//p)%p
        assert full
        def chi(a):
            return 1 if pow(a%p,(p-1)//2,p)==1 else -1
        eps=chi(regular)*chi(L//P)
        rows[p]=(r,w//p,regular,full,eps,eps*chi(1-r))
        upper=sum((X**(i*q) for i in range(q)),nmod_poly([],p))
        U=int(upper.resultant(H))
        assert U
        tags[p]=U,chi(U)

    print("complete low stationary census at 6889",rows,flush=True)
    assert set(rows)=={167,997,2657}
    candidates=[p for p in primes_to(163) if q<p]
    assert len(candidates)==15 and all(pow(p,41,n)!=1 for p in candidates)
    assert tags=={167:(152,1),997:(398,-1),2657:(83,1)}
    print("low swapped tags",tags,flush=True)
    return rows


def progression(d,bound):
    s=2*d
    N=(bound-1)//s
    flags=bytearray(b'\1')*(N+1)
    flags[0]=0
    for p in primes_to(isqrt(bound)):
        if s%p==0:
            continue
        a=(-pow(s,-1,p))%p
        if 1+s*a==p:
            a+=p
        if a<=N:
            flags[a::p]=b'\0'*((N-a)//p+1)
    return (1+s*i for i,b in enumerate(flags) if b)


def strip_split(W,d,bound):
    seq=progression(d,bound)
    cnt=0
    found=[]
    while block:=list(islice(seq,8000)):
        cnt+=len(block)
        G=W.gcd(fmpz(prod(block)))
        if G!=1:
            for p in block:
                if G%p!=0:
                    continue
                e=0
                while W%p==0:
                    W//=p
                    e+=1
                found.append((p,e))
    return W,cnt,found


def read(path):
    with path.open('rb') as f:
        res=[]
        for _ in range(2):
            count,=unpack('<I',f.read(4))
            A=[]
            for _ in range(count):
                k,=unpack('<I',f.read(4))
                raw=f.read(k)
                assert len(raw)==k
                A.append(int.from_bytes(raw,'little',signed=True))
            res.append(fmpz_poly(A))
        assert not f.read(1)
        return tuple(res)


def digest(x):
    return sha256(abs(int(x)).to_bytes((x.bit_length()+7)//8,'big')).hexdigest()


def isolated_upper_prime():
    p,q,n=978239,83,6889
    X=nmod_poly([0,1],p)
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    G=F.gcd(X.pow_mod(n,F)-1)
    r=469002
    assert G==X-r and pow(r,q,p)==321875 and pow(r,n,p)==1
    mod=p*p
    z=pow(r,p,mod)
    assert pow(z,n,mod)==1
    v=(1+sum(pow(z,j,mod)*pow(j,-1,mod) for j in range(1,n+1)))%mod
    assert v==p*803435
    print("explicit independent upper singleton",p,r,v//p,flush=True)


def split_pencil_controls(n,L,w,j,v,k):
    q=83
    for p in (68891,358229,482231):
        g=int(primitive_root(p))
        r=pow(g,(p-1)//n,p)
        assert pow(r,n,p)==1 and pow(r,q,p)!=1
        H=nmod_poly([L%p]+[(L//i)%p for i in range(1,n+1)],p)
        z=r
        norms=[1,1]
        jets=[0,0]
        for i in range(1,n):
            h=int(i%q!=0)
            a=int(H(z))
            norms[h],jets[h]=norms[h]*a%p,(jets[h]*a+norms[h])%p
            z=z*r%p
        assert norms==[w%p,v%p] and jets==[j%p,k%p]
        print("direct full split pencil",p,norms,jets,flush=True)


def audit_split_cofactors(q,W,V,bound):
    from sympy import jacobi_symbol
    residuals=[]
    records=[]
    for d,Z in ((q,W),(q*q,V)):
        rem,cnt,fs=strip_split(Z,d,bound)
        print("cut",d,bound,cnt,fs,"remaining square:",rem.is_square(),flush=True)
        residuals.append(rem)
        records.append((cnt,fs))
    A,B=residuals
    js=int(jacobi_symbol(int(V%A),int(A))),int(jacobi_symbol(int(-W%B),int(B)))
    print("residual packet Jacobi tags",js,flush=True)
    if bound==10**10:
        assert records==[(5548780,[(167,1),(997,1),(2657,1)]),
                         (66973,[(978239,1)])]
        assert js==(1,1) and not A.is_square() and not B.is_square()

    return residuals,records,js


def large(cached,bound,emit):
    n=6889
    q=83
    M=1<<(n.bit_length()-1)
    assert 6*M<4*n<7*M
    t=monotonic()
    L=lcm(*range(1,n+1))
    if cached is None:
        P=Packet(n)
        rel=relative_constant_channel(P,(P.reduce(folded(n,n,L)),fmpz_poly([1])),q)
    else:
        assert sha256(cached.read_bytes()).hexdigest()=="1dbf3483150f8b1137c63543c5ea3a82b3b94a152b6af4c0b71329fd17519c30"
        rel=read(cached)
    l=terminal(q,(folded(n,q,L),fmpz_poly([1])))
    print("lower period projected",monotonic()-t,flush=True)
    u=terminal(q,rel)
    print("upper period projected",monotonic()-t,flush=True)
    W,J=norm_jet(q,l)
    V,K=norm_jet(q,u)
    print("bit lengths:",*(x.bit_length() for x in (W,J,V,K)),flush=True)
    print("collision gcds:",W.gcd(J),V.gcd(K),W.gcd(V),flush=True)
    hashes=tuple(digest(x) for x in (W,J,V,K))
    assert hashes==(
        "3fee2882f6fb2a36b2c42798ec9c5710c3ff7982806a005a04e04db90b5b0e9d",
        "087d1913f45f3182169344f61e14da136191012e062086e987422a967e73558c",
        "b2c831c0653e13d13081aac91707ab19b24f27de64f4842ad918d80a66cfaba6",
        "3805b65e46f18474738176661a13d98903db65524d2433504236c048578bb54b",
    )
    assert (W.gcd(J),V.gcd(K),W.gcd(V))==(1,1,1)
    print("norm and jet digests:",*hashes,flush=True)
    for (a,b),(c,d) in (l,u):
        print("quad content",a.gcd(b),"area bits",(b*c-a*d).bit_length(),flush=True)
    print("primitive cross split:",content_cuts(q,l[0],u[0]),flush=True)
    split_pencil_controls(n,L,W,J,V,K)
    if emit:
        with emit.open('wb') as f:
            for x in (W,J,V,K,*l[0],*l[1],*u[0],*u[1]):
                z=int(x)
                N=(z.bit_length()+8)//8
                f.write(N.to_bytes(4,'little'))
                f.write(z.to_bytes(N,'little',signed=True))
    if (W.gcd(J),V.gcd(K),W.gcd(V))==(1,1,1) and bound is not None:
        audit_split_cofactors(q,W,V,bound)


def cached_audit(path,bound):
    q=83;n=q*q
    with path.open('rb') as f:
        xs=[]
        for _ in range(12):
            N=int.from_bytes(f.read(4),'little')
            b=f.read(N)
            assert N and len(b)==N
            xs.append(fmpz(int.from_bytes(b,'little',signed=True)))
        assert not f.read(1)
    w,j,v,k,a,b,c,d,e,f,g,h=xs
    assert (w,j)==norm_jet(q,((a,b),(c,d)))
    assert (v,k)==norm_jet(q,((e,f),(g,h)))
    assert (w.gcd(j),v.gcd(k),w.gcd(v))==(1,1,1)
    audit_split_cofactors(q,w,v,bound)


if __name__=='__main__':
    ap=ArgumentParser(__doc__)
    ap.add_argument('--full',action='store_true')
    ap.add_argument('--relative',type=Path)
    ap.add_argument('--bound',type=int)
    ap.add_argument('--emit',type=Path)
    ap.add_argument('--pencils',type=Path)
    args=ap.parse_args()
    verify_controls()
    verify_actual_orientations()
    verify_crt_content()
    q83_low_contacts()
    isolated_upper_prime()
    verify_quartic_boundary()
    if args.pencils:
        cached_audit(args.pencils,args.bound or 10**10)
    if args.full:
        large(args.relative,args.bound,args.emit)
