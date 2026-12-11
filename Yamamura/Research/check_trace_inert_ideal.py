"""Exact upper reciprocal-order-two filter. Python + python-flint."""
import argparse
from math import lcm
from time import monotonic

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import factorint, isprime


def chebyshev_sum(a, t):
    """a0 + sum_j>=1 aj (x^j+x^-j), where t=x+x^-1."""
    p=q=fmpz_poly()
    for j in range(len(a)-1,0,-1):
        p,q=t*p-q+a[j],p
    return t*p-2*q+a[0]


def polynomials(q):
    assert q >=3 and isprime(q)
    X=fmpz_poly([0,1])
    n=q*q
    m=(n+1)//2
    L=fmpz(lcm(*range(1,n+1)))
    P=chebyshev_sum([2*(L//m)]+[L//(m+i)+L//(m-i) for i in range(1,m)]+[L],X)
    Cq=chebyshev_sum([0]*q+[1],X)
    B=chebyshev_sum([1]*((q+1)//2),Cq)
    assert P.degree()==m and B.degree()==q*(q-1)//2
    return P,B


def certify(q):
    st=monotonic()
    P,B=polynomials(q)
    f,g=P%B,P.derivative()%B
    # Remove rational scalar factors from each separately; retain separately.
    c0=abs(f.content())
    c1=abs(g.content())
    assert c0 and c1
    f=f//c0
    g=g//c1
    # A prime also dividing one of the discarded scalar parts remains eligible
    # unless it passes the actual same-place reduction below.
    d0=abs(B.resultant(f)); assert d0>0
    print(f"q={q} first result bit length={int(d0).bit_length()} elapsed={monotonic()-st:.3f}",flush=True)
    d1=abs(B.resultant(g)); assert d1>0
    d=(d0*c0).gcd(d1*c1)
    # Because only prime support matters, keeping one copy of each content is enough.
    print(f"q={q} second result bit length={int(d1).bit_length()} "
          f"gcd bits={int(d).bit_length()} elapsed={monotonic()-st:.3f}",flush=True)
    if d > 10**40:
        print(f"q={q} common resultant support not factored",flush=True)
        return None
    poss=factorint(int(d))
    assert all(isprime(p) for p in poss)
    assert d==__import__("math").prod(p**v for p,v in poss.items())
    surviving=[]
    for p in poss:
        if p%(q*q)!=q*q-1: continue
        pp,bb=(nmod_poly([int(c%p) for c in G.coeffs()],p) for G in (P,B))
        hh=pp.gcd(bb).gcd(pp.derivative())
        if hh.degree(): surviving.append((p,hh.degree()))
    print(f"q={q} factors={poss} true order-two primes and half-degrees={surviving} "
          f"elapsed={monotonic()-st:.3f}",flush=True)
    return surviving


def lower_inverse(q):
    """All rational candidates for reciprocal collision at conductor q, incl. p<=q²."""
    assert q>=3 and isprime(q)
    n=q*q
    h=(q-1)//2
    X=fmpz_poly([0,1])
    B=chebyshev_sum([1]*(h+1),X)
    L=fmpz(lcm(*range(1,n+1)))
    c=[fmpz(0) for _ in range(q)]
    c[0]=L
    for j in range(1,n+1): c[j%q]+=L//j
    S=chebyshev_sum([2*c[0]]+[c[j]+c[q-j] for j in range(1,h+1)],X)
    a=b=fmpz_poly()
    for j in range(h,0,-1):
        a,b=X*a-b+c[j]-c[q-j],a
    U=a
    D=abs(B.resultant(S)).gcd(abs(B.resultant(U)))
    if not D or D>10**40:
        print(f"q={q} lower gcd bits={int(D).bit_length()} not factored",flush=True)
        return None
    poss=factorint(int(D)); assert all(isprime(p) for p in poss)
    assert D==__import__("math").prod(p**v for p,v in poss.items())
    surviving=[]
    for p in poss:
        if p%q!=q-1 or p==2: continue
        s,u,b=(nmod_poly([int(c%p) for c in G.coeffs()],p) for G in (S,U,B))
        if s.gcd(u).gcd(b).degree():
            aa=nmod_poly([int(C%p) for C in c],p)
            assert aa.gcd(nmod_poly([1]*q,p)).degree()
            surviving.append(p)
    print(f"q={q} lower reciprocal gcd factors={poss} surviving inverse primes={surviving}",flush=True)
    return surviving


def small():
    count=0
    X=fmpz_poly([0,1])
    for q in (3,5,7,11,13,17):
        P,B=polynomials(q); n=q*q;m=(n+1)//2
        L=fmpz(lcm(*range(1,n+1)))
        F=fmpz_poly([L]+[L//i for i in range(1,n+1)])
        W=F+X*fmpz_poly(F.coeffs()[::-1])
        # Pull back W and B independently by an explicit Laurent-binomial expansion.
        from math import comb
        b=B.degree()
        for G,degree,T in ((P,m,W),(B,b,fmpz_poly([int(i%q==0) for i in range(q*(q-1)+1)]))):
            coeff=[0]*(2*degree+1)
            for i,a in enumerate(G.coeffs()):
                for j in range(i+1):
                    coeff[degree+i-2*j]+=a*comb(i,j)
            assert fmpz_poly(coeff)==T
        for p in (n-1,2*n-1,4*n-1,6*n-1,8*n-1,10*n-1,12*n-1,14*n-1,16*n-1):
            if not isprime(p): continue
            pp,bb,ff=(nmod_poly([int(c%p) for c in G.coeffs()],p) for G in (P,B,F))
            A=ff.gcd(nmod_poly([int(i%q==0) for i in range(q*(q-1)+1)],p))
            assert A.degree()==2*pp.gcd(pp.derivative()).gcd(bb).degree()
            count+=1
    print("direct split comparison at inverse Frobenius:",count)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('q',nargs='*',type=int)
    parser.add_argument('--lower',action='store_true')
    args=parser.parse_args()
    if not args.q: small()
    else:
        for q in args.q: (lower_inverse if args.lower else certify)(q)
