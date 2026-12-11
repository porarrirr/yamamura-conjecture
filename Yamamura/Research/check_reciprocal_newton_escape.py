"""Independent integer checks for the 2-adic reciprocal orbit obstruction."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import comb, isqrt, lcm
from time import monotonic
import resource

from flint import fmpz_mod_poly_ctx, fmpz_poly

X=fmpz_poly([0,1])


def v2(n):
    return (abs(n)&-abs(n)).bit_length()-1 if n else 1000000


def primes(n):
    s=bytearray(b"\1")*(n+1)
    s[:2]=b"\0\0"
    for p in range(2,isqrt(n)+1):
        if s[p]:
            s[p*p::p]=b"\0"*((n-p*p)//p+1)
    return [i for i in range(2,n+1) if s[i]]


def traces(k):
    L=[fmpz_poly([2]),X]
    for i in range(2,k+1):
        L.append(X*L[-1]-L[-2])
    return L[:k+1]


def trace_poly(g):
    T=traces(g//2)
    L=lcm(*range(1,g))
    return L*T[g//2]+sum((L//j)*T[abs(g//2-j)] for j in range(1,g))


def trace_at(q,k,P):
    a,b=2+q*0,q
    for bit in bin(k)[2:]:
        u=(a*a-2)%P
        v=(a*b-q)%P
        if bit=="1":
            a,b=v,(b*b-2)%P
        else:
            a,b=u,v
    return a


def mod_certificates(G):
    ps=primes(4*G+3000)
    powers=first2=first=checked=0
    for g in range(2,G+1,2):
        f=trace_poly(g)
        assert f.degree()==g//2
        found=False
        for p in ps:
            if p<=g:
                continue
            ctx=fmpz_mod_poly_ctx(p)
            P=ctx(f.coeffs())
            x=ctx([0,1])
            if P.degree()!=f.degree():
                continue
            y=trace_at(x,g,P)
            Q=P.compose_mod(y,P)
            E=P.gcd(Q)
            first_step=E.degree()==0
            if first_step:
                D=E
            else:
                D=E.gcd(P.compose_mod(trace_at(y,g,P),P))
            if D.degree()==0:
                found=True
                if g&(g-1)==0:
                    # For dyadic gaps also find an actual one-step certificate.
                    if not first_step:
                        continue
                first+=first_step
                first2+=not first_step
                powers+=bool((g&(g-1))==0)
                checked+=1
                break
        assert found and checked==g//2
    return checked,first,first2,powers


def teichmuller_taylor(g,order,cap):
    """Use integral coefficients at a 2-adic unit times L/T, no root approximation."""
    h=(g-1).bit_length()-1
    T=1<<h
    mod=1<<40
    S=[0]+[((1<<(h-v2(i)))*pow(i>>v2(i),-1,mod))%mod for i in range(1,g)]
    C=[T]+[(S[i]+S[g-i])%mod for i in range(1,g)]+[T]
    assert C==C[::-1]
    basis=[(1,0)] if order==1 else [(1,0),(0,1),(-1,-1)]
    A=[]
    for j in range(cap+1):
        a=b=0
        for i in range(j,g+1):
            c=C[i]*comb(i,j)
            x,y=basis[i%order]
            a=(a+c*x)%mod
            b=(b+c*y)%mod
        A.append(min(v2(a),v2(b)))
    return A


def primitive_three_centers(G):
    counts=Counter()
    anchors=[]
    for h in range(2,G.bit_length()):
        T=1<<h
        mod=1<<32
        pref=[0,0,0]
        for g in range(2,2*T+1):
            j=g-1
            v=v2(j)
            pref[j%3]=(pref[j%3]+(1<<(h-v))*pow(j>>v,-1,mod))%mod
            if g>T and g<=G and g%2==0 and (2*T-g)%3==0 and g!=2*T:
                B=(-T+3*pref[(2*g)%3]-sum(pref))%mod
                c=v2(B)
                assert c<32
                nu=v2(g)
                counts["centers"]+=1
                counts["constant_v1"]+=c==1
                counts["constant_v_ge_2"]+=c>=2
                if c>nu+1:
                    counts["deep"]+=1
                    if len(anchors)<12:
                        anchors.append((g,nu,c,c-nu))
    return dict(counts),anchors


def squaring(delta):
    # At delta=1 the lower bound 2 is enough, even for the -1 branch.
    return 2*delta if delta<1 else delta+1


def dyadic_newton(max_k):
    points=0
    for k in range(3,max_k+1):
        g=1<<k
        h=k-1
        T=g//2
        endpoint=h
        vv=[endpoint]+[h+k-2*v2(i) for i in range(1,g)]+[endpoint]
        assert vv[T]==1 and vv.count(1)==1 and vv==vv[::-1]
        # Endpoints and the unique minimum suffice to check the two
        # elementary bounds used for the nonzero slopes.
        assert all(vv[i]+i>endpoint for i in range(1,g+1))
        hull=[]
        for x,y in enumerate(vv):
            while len(hull)>=2:
                a,b=hull[-2]
                c,d=hull[-1]
                if (d-b)*(x-c)<(y-d)*(c-a):
                    break
                hull.pop()
            hull.append((x,y))
        slopes=[abs(Fraction(d-b,c-a)) for (a,b),(c,d) in zip(hull,hull[1:])]
        assert Fraction(1,T)<=min(slopes)<=max(slopes)<1
        assert g*min(slopes)>max(slopes)
        points+=g+1
    return points


def small_controls(G):
    coefficients=0
    for g in range(4,G+1,2):
        nu=v2(g)
        T=1<<((g-1).bit_length()-1)
        for order in (1,3):
            if order==3 and (2*T-g)%3!=0:
                continue
            A=teichmuller_taylor(g,order,g)
            assert A[1]==nu
            for j,V in enumerate(A[1:],1):
                assert V>=nu-v2(j)
                if g!=2*T and j<=1<<nu:
                    assert V==nu-v2(j)
                coefficients+=1
    for r in range(1,13):
        for d in range(1,101):
            v=Fraction(1,1<<r)+Fraction(1,d*(1<<r))
            for _ in range(r):
                v=squaring(v)
            assert v>1
    return coefficients


if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("--trace",type=int,default=1024)
    ap.add_argument("--centers",type=int,default=8192)
    args=ap.parse_args()
    t=monotonic()
    assert teichmuller_taylor(46,3,3)[:3]==[3,1,0]
    print("Taylor and depth controls",small_controls(128),flush=True)
    print("Dyadic Newton polygon points",dyadic_newton(17),flush=True)
    print("Unit center ledger",primitive_three_centers(args.centers),flush=True)
    print("Trace obstruction (gaps,one step,two steps,dyadic trial matches)",
          mod_certificates(args.trace),flush=True)
    print("seconds",monotonic()-t,"peak KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

