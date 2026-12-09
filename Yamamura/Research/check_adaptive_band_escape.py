"""Exact finite checks for adaptive-band escape (not a proof of the AP theorem)."""
from math import isqrt, lcm
import sympy as S
from sympy import Poly
X = S.Symbol('X')


def band(n,p):
    t=1
    while t*p<=n: t*=p
    return n//t


def cell(k,B):
    a,b=3*2**(k-1),7*2**(k-2)
    cuts={a,b}
    for p in list(S.primerange(3,B+1)):
        t=1
        while t*p<=a: t*=p
        while t<=b:
            cuts.update(j*t for j in range(1,p+1) if a<j*t<b)
            t*=p
    cuts=sorted(cuts)
    lo,hi=max(zip(cuts,cuts[1:]),key=lambda z:z[1]-z[0])
    assert (hi-lo)*(len(cuts)-1)>=b-a
    assert len(cuts)-1<=1+2*B*B
    return lo,hi


def gpoly(p,m):
    return Poly(sum(pow(i,-1,p)*X**(i-1) for i in range(1,m+1)),X,modulus=p)


def modulus(k,B,Y,J):
    lo,hi=cell(k,B)
    M=2
    for p in S.primerange(3,Y+1):
        M=lcm(M,p,p-1)
        ms=[band(lo,p)] if p<=B else range(1,min(J,p-1)+1)
        if p<=B: assert band(hi-1,p)==ms[0]
        for m in ms:
            _,fs=gpoly(p,m).factor_list()
            assert sum(f.degree()*e for f,e in fs)==m-1
            for f,e in fs: M=lcm(M,p**f.degree()-1)
    return lo,hi,M


def geom(x,N,g):
    """Return x^N, 1+x+...+x^(N-1) modulo g; independent of factorization."""
    one=Poly(1,X,modulus=g.get_modulus())
    u,v=one,Poly(0,X,modulus=g.get_modulus())
    for bit in bin(N)[2:]:
        v=(v*(one+u)).rem(g); u=(u*u).rem(g)
        if bit=='1': v=(v+u).rem(g); u=(u*x).rem(g)
    return u,v


def res_mod(a,b,p):
    # Integer resultant of lifted coefficients: specialization commutes.
    a=Poly(a.as_expr(),X); b=Poly(b.as_expr(),X)
    return int(S.resultant(a,b))%p


def check_q(q,B,Y,J):
    n=q*q; count=0
    for p in S.primerange(3,Y+1):
        m=band(n,p)
        if p>B and m>J: continue
        assert n%p and (q-1)%(p-1)==0
        if m>1:
            g=gpoly(p,m).monic(); x=Poly(X,X,modulus=p)
            xq,f1=geom(x,q,g); _,f2=geom(xq,q,g)
            assert f1==Poly(1,X,modulus=p) and f2==f1
        count+=2
    return count


def full_small(q,p):
    n=q*q; L=lcm(*range(1,n+1))
    a=Poly((L%p)+sum(((L//j)%p)*X**j for j in range(1,n+1)),X)
    # Direct reduction of all n+1 coefficients.
    e=0;t=1
    while t*p<=n: t*=p;e+=1
    m=n//t; u=(L//t)%p
    for d in (q,n):
        phi=Poly(S.cyclotomic_poly(d,X),X)
        direct=res_mod(phi,a.rem(phi),p)
        h=Poly(sum(pow(i,-1,p)*X**i for i in range(1,m+1)),X)
        r=res_mod(phi,h,p)
        predicted=pow(u,int(S.totient(d)),p)*r%p
        assert direct==predicted,(q,p,d,direct,predicted)
    return 2


def main():
    total=0
    for k,B,Y,J in [(36,5,7,2),(60,7,11,2),(90,11,17,3),(126,13,23,3)]:
        lo,hi,M=modulus(k,B,Y,J)
        start=isqrt(lo)+1; end=isqrt(hi-1)
        t=(start-1+M-1)//M
        for j in range(t,t+20000):
            q=1+j*M
            if q>end: break
            if S.isprime(q):
                assert lo<q*q<hi
                c=check_q(q,B,Y,J);total+=c
                print('cell',k,B,Y,J,'modulus bits',M.bit_length(),'q',q,'checks',c)
                break
        else:
            raise AssertionError('search cap reached')
        assert q<=end and S.isprime(q), (k,B,Y,J,M.bit_length())
    full=0
    for q in (5,7,11):
        for p in (3,5,7,11,13,17):
            if p<=q*q: full+=full_small(q,p)
    dyadic=0
    for q in (5,7):
        n=q*q; k=n.bit_length()-1
        assert 3*2**(k-1)<=n<7*2**(k-2)
        L=lcm(*range(1,n+1))
        a=Poly((L%8)+sum(((L//j)%8)*X**j for j in range(1,n+1)),X)
        for d in (q,n):
            phi=Poly(S.cyclotomic_poly(d,X),X)
            assert res_mod(phi,a.rem(phi),8)==1
            dyadic+=1
    q,p=321301,34411444211
    n=q*q
    assert all(q%d for d in range(2,isqrt(q)+1))
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert 2*p<=n<3*p and p*p>n
    r=(pow(2,n,p)+1)*pow(3,-1,p)%p
    assert r==19217153973 and pow(r,(p-1)//2,p)==p-1
    print('PASS',total,'compressed factor checks;',full,'direct full coefficient/resultant checks;',dyadic,'direct mod-8 norms; one explicit larger-prime witness',n,p)

if __name__=='__main__': main()
