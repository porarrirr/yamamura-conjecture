"""Exact short-gap reciprocal trace certificates for the actual F_n."""
from math import gcd, isqrt, prod
from resource import RUSAGE_SELF, getrusage
from time import monotonic

import sympy as sp

Y = sp.symbols("Y")
# Root, least prime > root^2, its unit resultant and a square root,
# then an independent rescuing prime and its normalized unit resultant.
FAILURES = (
    (5, 29, 22, 14, 37, 13),
    (7, 53, 15, 11, 61, 33),
    (21, 443, 286, 27, 449, 380),
    (79, 6247, 6139, 2810, 6257, 3333),
    (81, 6563, 1570, 1183, 6569, 4444),
)


def trim(A):
    while A and not A[-1]:
        A.pop()
    return A


def poly(A, p):
    return sp.Poly.from_list(list(reversed(A)), Y, modulus=p)


def result(A0, B0, p):
    A, B, v = trim(list(A0)), trim(list(B0)), 1
    if not A or not B:
        return 0
    if len(A)<len(B):
        if (len(A)-1)*(len(B)-1)%2:
            v=p-1
        A,B=B,A
    while len(B)>1:
        m,n=len(A)-1,len(B)-1
        z=B[-1]
        inv=pow(z,-1,p)
        for i in range(m,n-1,-1):
            a=A[i]*inv%p
            if a:
                for j in range(n):
                    A[i-n+j]=(A[i-n+j]-a*B[j])%p
        A=trim(A[:n])
        if not A:
            return 0
        v=v*pow(z,m-len(A)+1,p)%p
        if m*n%2:
            v=(-v)%p
        A,B=B,A
    return v*pow(B[0],len(A)-1,p)%p


def multiply(A, B, p):
    """Unsigned Kronecker embedding with a nonoverflowing coefficient slot."""
    if not A or not B:
        return []
    bound=min(len(A),len(B))*(p-1)**2
    width=max(1,(bound.bit_length()+7)//8)
    a=int.from_bytes(b"".join(x.to_bytes(width,"little") for x in A),"little")
    b=int.from_bytes(b"".join(x.to_bytes(width,"little") for x in B),"little")
    buf=(a*b).to_bytes(width*(len(A)+len(B)-1),"little")
    return [int.from_bytes(buf[j:j+width],"little")%p for j in range(0,len(buf),width)]


def add_into(A, B, z, p):
    if z:
        for j,b in enumerate(B):
            A[j]=(A[j]+z*b)%p


def next_cheb(A, B, p):
    """YA-B, allowing B shorter."""
    C=[0]+A[:]
    for i,b in enumerate(B):
        C[i]=(C[i]-b)%p
    return C


def signed_trace(n,p,F):
    # T_k=x^k+x^-k; U_k=(x^(k+1)-x^(-k-1))/(x-x^-1).
    g=p-n; h=g//2; m=(n-1)//2
    q=[0]*n
    for i,f in enumerate(F):
        q[(i-h)%n]=(q[(i-h)%n]+f)%p
    D=[0]*(m+1)
    E=[0]*(m+1)
    A=[0]*m
    D[0]=1
    E[0]=2*q[0]%p
    T0,T=[2],[0,1]
    U0,U=[],[1]
    for k in range(1,m+1):
        add_into(D,T,1,p)
        add_into(E,T,(q[k]+q[-k])%p,p)
        add_into(A,U,(q[k]-q[-k])%p,p)
        T0,T=T,next_cheb(T,T0,p)
        U0,U=U,next_cheb(U,U0,p)
    E=trim(E)
    A=trim(A)
    if h<=m:
        # Check the short-tail expression independently (before any trace resultant).
        E0=[0]*(h+1)
        E0[0]=2*pow(h,-1,p)%p
        T0,T=[2],[0,1]
        for k in range(1,h+1):
            c=1 if k==h else (pow(h-k,-1,p)+pow(h+k,-1,p))%p
            add_into(E0,T,c,p)
            T0,T=T,next_cheb(T,T0,p)
        assert E0==E
    if g==2:
        assert E==[2,1]
        C=[0]*m
        V0,V=[],[1]
        for k in range(1,m+1):
            add_into(C,V,0 if k==1 else 2*pow(k+1,-1,p)%p,p)
            V0,V=V,next_cheb(V,V0,p)
        assert trim(C)==A
    E2=multiply(E,E,p)
    A2=multiply(A,A,p)
    W=[0]*(max(len(E2),len(A2)+2))
    add_into(W,E2,1,p)
    add_into(W,A2,4,p)
    for i,a in enumerate(A2):
        W[i+2]=(W[i+2]-a)%p
    return result(D,W,p)*pow(pow(4,m,p),-1,p)%p


def strict_q3(s):
    n=s*s; K=n.bit_length()-1
    return s%2==1 and 6*2**K<=4*n<7*2**K


def cert(s,p):
    n=s*s
    assert strict_q3(s) and p>n and sp.isprime(p)
    F=[1]+[pow(i,-1,p) for i in range(1,n+1)]
    direct=result([1]*n,F,p)
    assert direct==signed_trace(n,p,F)
    return direct


def controls():
    for s,p,R,x,other,S in FAILURES:
        assert p==sp.nextprime(s*s)
        assert cert(s,p)==R and x*x%p==R!=0
        assert cert(s,other)==S and pow(S,(other-1)//2,other)==other-1
        print(f"{s}^2: least p={p} is locally square; p={other} is a nonsquare-unit witness",flush=True)
    # Six consecutive primes, not a selected subset of the short interval.
    panel = ((1693,924,262),(1697,1312,90),(1699,449,791),
             (1709,802,77),(1721,248,362),(1723,451,857))
    assert [p for p,_,_ in panel]+[1733]==list(sp.primerange(1682,1734))
    for p,w,r in panel:
        assert cert(41,p)==w and r*r%p==w!=0
    assert cert(41,1733)==636 and pow(636,866,1733)==1732
    print("41^2: the first six above-degree primes are all locally square; the seventh is not",flush=True)
    assert cert(57,3251)==1648 and pow(1648,1625,3251)==3250
    # Mod-p zero is not an answer about parity or local squareness.
    n,p=25,31
    F=[1]+[pow(i,-1,p) for i in range(1,n+1)]
    G=poly([1]*n,p)
    P=poly(F,p)
    D=G.gcd(P)
    assert D==poly([8,-6,1],p) and cert(5,p)==0
    tilts=[]
    for x in (2,4):
        y=pow(x,p,p*p)
        assert pow(y,n,p*p)==1
        r=(1+sum(pow(y,j,p*p)*pow(j,-1,p*p) for j in range(1,n+1)))%(p*p)
        assert r%p==0 and r>0
        tilts.append(r//p)
    assert tilts==[10,6]
    withcomp=int(G.exquo(D).resultant(P))%p
    assert withcomp==1 and prod(tilts)%p==29 and pow(29,15,p)==30
    print("5^2 at p=31: valuation exactly two; normalized resultant unit 29 nonsquare")


def small_angular_ledgers():
    count=0
    for n in range(3,102,2):
        for p0 in list(sp.primerange(n+1,n+18))[:3]:
            p=int(p0)
            F=[1]+[pow(i,-1,p) for i in range(1,n+1)]
            R=int(poly([1]*n,p).resultant(poly(F,p)))%p
            assert R==signed_trace(n,p,F)==result([1]*n,F,p)
            count+=1
    return count


def helper_cuts():
    # Exact univariate candidate bound for gaps 2,4,6. Multiple Frobenius
    # moments can remove all but a few rational prime factors.
    C=[sp.Integer(2),Y]
    for _ in range(2,7):
        C.append(sp.expand(Y*C[-1]-C[-2]))
    predicted=({2:2},{2:4,3:6,17:1},{2:15,3:2,5:30,97:1,197:1,349:1,7109:1})
    for g,expected in zip((2,4,6),predicted):
        h=g//2
        E0=C[h]+sp.Rational(2,h)+sum(
            (sp.Rational(1,j)+sp.Rational(1,g-j))*C[h-j] for j in range(1,h))
        E=sp.Poly(E0,Y,domain=sp.QQ).clear_denoms()[1]
        P=sp.Poly(Y,Y,domain=sp.QQ)
        W=sp.Poly(C[g],Y,domain=sp.QQ)
        R=0
        for _ in range(1,h+2):
            P=W.compose(P).rem(E)
            D=E.compose(P).rem(E).clear_denoms()[1]
            if D:
                R=gcd(R,abs(int(E.resultant(D))))
        assert R==prod(p**e for p,e in expected.items())
        assert all(sp.isprime(p) for p in expected)
        assert all(isqrt(p-g)**2!=p-g for p in expected if p>g)
    print("At gaps 2,4,6 the symmetric trace term has no zero at any odd-square n")


if __name__=="__main__":
    a=monotonic()
    controls()
    print(f"{small_angular_ledgers()} independent small dense checks")
    helper_cuts()
    print(f"PASS {monotonic()-a:.2f} s / {getrusage(RUSAGE_SELF).ru_maxrss} KiB")
