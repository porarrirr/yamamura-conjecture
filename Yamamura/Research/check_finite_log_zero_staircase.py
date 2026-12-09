"""Exact modular controls for finite-log-zero wild staircase; Python 3 + SymPy."""
from math import comb, isqrt
import sys
import sympy as S
from sympy.polys.galoistools import gf_irreducible_p
from sympy.polys.domains import ZZ


def vp(x,p):
    if not x:return 10**9
    v=0
    while x%p==0:x//=p;v+=1
    return v


def direct(p,m,a,j,kind,t=None):
    # Direct normalized coefficient evaluation in the tame ring and
    # wild power basis, followed by conversion to the Eisenstein basis.
    n=m*p**a; h=0
    while p**(h+1)<=m:h+=1
    k=a-j+1; K=h+2*k+2; M=p**K; w=p**j; step=w//p; e=w-step
    if kind=='split':
        lift=pow(t,p**(K-1),M)
        assert pow(lift,m,M)==1 and lift%p==t
        powers=[(pow(lift,i,M),) for i in range(m)]
    else:
        # Exact primitive cubic root of unity, polynomial X^2+X+1.
        assert m%3==0 and p%3==2
        powers=[(1,0),(0,1),(M-1,M-1)]*(m//3)
    dim=len(powers[0]); A=[[0]*dim for _ in range(w)]
    for i in range(1,n+1):
        v=vp(i,p);c=p**(h+a-v)*pow(i//p**v,-1,M)%M
        for b,val in enumerate(powers[i%m]):
            term=c*val; A[i%w][b]=(A[i%w][b]+term)%M
            A[0][b]=(A[0][b]-term)%M
    log=[sum(pow(r,-1,p)*powers[r%m][b] for r in range(1,p))%p for b in range(dim)]
    d=1 if any(log) else (3 if kind=='split' else 2)
    for i in range(e,w):
        for r in range(p-1):
            for b in range(dim): A[i-e+r*step][b]=(A[i-e+r*step][b]-A[i][b])%M
    C=[[0]*dim for _ in range(e)]
    for i in range(e):
        if any(A[i]):
            for q in range(i+1):
                z=comb(i,q)%M
                for b in range(dim): C[q][b]=(C[q][b]+z*A[i][b])%M
    weights=[e*min(vp(c,p) for c in row)+i for i,row in enumerate(C)]
    expected=e*(h+2*k)+d*step
    assert min(weights)==expected,(p,m,a,j,d,min(weights),expected)
    assert weights.count(expected)==1
    return d,expected


def check_logs():
    x=S.symbols('x');counts={1:0,2:0}; checked=0
    for p in S.primerange(3,100):
        f=S.Poly(sum(pow(r,-1,p)*x**r for r in range(1,p)),x,modulus=p)
        for g,mult in f.factor_list()[1]:
            if g.degree()==1 and (g.eval(0)==0 or g.eval(1)==0): continue
            expected=2 if g.degree()==1 else 1
            assert mult==expected and gf_irreducible_p([int(c)%p for c in g.all_coeffs()],p,ZZ)
            counts[mult]+=1
        checked+=1
    return checked,counts


def check_count():
    N=0
    for p in [3,5,7,11,59]:
      for a in range(1,12):
       for h in range(4):
        for s in range(h+2*a+5):
         for d in ([1] if p==3 else [1,2,3]):
          for f in [1,2,3,5]:
           val=f*s
           for j in range(1,a+1):
            e=(p-1)*p**(j-1); k=a-j+1
            val+=f*min(e*s,e*(h+2*k)+d*p**(j-1))
           assert val%2==(f*(s+d*min(a,max(0,(s-h-1)//2))))%2
           N+=1
    return N


def scan():
    # For these three primes, the QR subgroup has odd order.
    # Test all nonidentity split finite-log zeros of odd order and all
    # odd p-free m in range divisible by their exact order.
    # h is a fixed upper bound on denominator valuation for the scan.
    for p,N in [(59,1000000),(83,500000),(179,300000)]:
        roots=[t for t in range(2,p) if pow(t,(p-1)//2,p)==1 and
               sum(pow(t,r,p)*pow(r,-1,p) for r in range(1,p))%p==0]
        h=0
        while p**(h+1)<=N:h+=1
        mod=p**(h+3);scale=p**h
        cs=[0]*(N+1)
        for k in range(1,N+1):
            v=vp(k,p)
            cs[k]=p**(h-v)*pow(k//p**v,-1,mod)%mod
        hits=[];sq=[];count=0
        for t in roots:
            d=next(i for i in range(1,p) if pow(t,i,p)==1)
            lift=pow(t,p**(h+2),mod);powers=[pow(lift,i,mod) for i in range(d)]
            L2=sum(pow(t,r,p)*pow(r,-2,p) for r in range(1,p))%p
            c=L2*pow(1-t,-1,p)%p
            H=0
            for m in range(1,N+1):
                H=(H+cs[m]*powers[m%d])%mod
                if m%d or m%2==0 or m%p==0:continue
                count+=1
                if (H+scale*p*p*(m*c%p))%mod==0:hits.append((t,m))
                if isqrt(m)**2==m and H%(scale*p)==0:sq.append((t,m))
        print(p,roots,count,'deep corrected seeds',hits,'shallow square seeds',sq)
        assert not hits and not sq

    p=11; N=1000000; h=0
    while p**(h+1)<=N:h+=1
    scale=p**h;mod=p**(h+3);powers=[(1,0),(0,1),(-1,-1)]
    L2=[sum(pow(r,-2,p)*powers[r%3][j] for r in range(1,p))%p for j in range(2)]
    a,b=L2;c,d=((2*a-b)*pow(3,-1,p)%p,(a+b)*pow(3,-1,p)%p)
    A=[0,0];hits=[];sq=[];count=0
    for m in range(1,N+1):
        v=vp(m,p);term=p**(h-v)*pow(m//p**v,-1,mod)%mod
        for j in range(2):A[j]=(A[j]+term*powers[m%3][j])%mod
        if m%3 or m%2==0 or m%p==0:continue
        count+=1
        if all((A[j]+scale*p*p*(m*[c,d][j]%p))%mod==0 for j in range(2)):
            hits.append(m)
        if isqrt(m)**2==m and all(v%(scale*p)==0 for v in A):sq.append(m)
    print(p,count,'deep corrected seeds',hits,'shallow square seeds',sq)
    assert not hits and not sq


if __name__=='__main__':
    print('finite log factors:',check_logs())
    cases=[(7,3,1,1,'split',2),(7,3,3,1,'split',2),(7,3,2,2,'split',2),
           (11,3,1,1,'quadratic'),(11,3,2,1,'quadratic'),(11,3,2,2,'quadratic'),
           (59,29,1,1,'split',4),(59,29,2,1,'split',4),(59,29,1,1,'split',5),
           (5,3,1,1,'quadratic'),(5,3,2,2,'quadratic')]
    for args in cases:print(args,direct(*args),flush=True)
    print('integer parity controls:',check_count())
    if '--scan' in sys.argv:scan()
