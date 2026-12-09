"""Finite checks for the quantitative log-window argument; not a proof of its asymptotic bound."""
from math import log, gcd, fsum
from itertools import combinations
from sympy import isprime, Poly, Symbol

PAIRS = [(5,11),(13,2731),(17,43691),(29,59),(41,83),(53,107),(89,179),(97,971)]

def chi(a,p):
    z=pow(a%p,(p-1)//2,p)
    return -1 if z==p-1 else z

def good(r,p,c,h):
    return {t for t in range(r) if chi(c*(1-pow(-2,c*pow(t,2*h,r),p))*pow(3,-1,p),p)==-1}

def band(n,p):
    q=1
    while p*q<=n: q*=p
    return q>1 and 2*q<=n<3*q

def phase_intervals(p,c,h,A,B):
    U,V=log(A),log(B)
    out=[]; e=0
    while True:
        a=(log(2/c)+e*log(p))/(2*h)
        b=(log(3/c)+e*log(p))/(2*h)
        if a>=V: return out
        if b>U: out.append((max(a,U),min(b,V)))
        e+=1

def intersection(a,b):
    return [(max(x,u),min(y,v)) for x,y in a for u,v in b if max(x,u)<min(y,v)]

def check_weighted(A,B,intervals,indicator,rho,M,h):
    actual=fsum(1/t for t in range(A,B) if indicator(t))
    expected=rho*fsum(b-a for a,b in intervals)
    # Upper bound in note, using p>=5 and at most two bands.
    bound=4*M/A*(1+2/(1-5**(-1/(2*h))))
    assert abs(actual-expected)<=bound+1e-10,(actual,expected,bound)

def direct(n,p):
    q=1
    while q*p<=n: q*=p
    a=[q%p]
    for k in range(1,n+1):
        d,v=k,1
        while d%p==0: d//=p; v*=p
        a.append((q//v)*pow(d,-1,p)%p)
    x=Symbol('x')
    return int(Poly.from_list([1]*n,x,modulus=p).resultant(Poly.from_list(a[::-1],x,modulus=p)))%p

def main():
    counts=0; freq=0; window=0; full=0
    for r,p in PAIRS:
        assert isprime(r) and isprime(p) and r%4==1 and p%4==3
        assert ((1<<r)+1)//3%p==0 and pow(-2,r,p)==1 and (-2)%p!=1
        for c in (1,5,9,13,21):
            for h in (1,2,3):
                if gcd(c,r*p)!=1 or (r-1)%(4*h): continue
                C=good(r,p,c,h)
                assert len(C)==(r-1)//2
                counts+=1
        for t in range(3,32,2):
            n=t*t
            if not band(n,p):continue
            d=n
            while d%p==0:d//=p
            predicted=pow(2,-(d-1),p)*(1-pow(-2,d,p))*pow(3,-1,p)%p
            assert direct(n,p)==predicted
            full+=1
    for (r,p),(s,q) in combinations(PAIRS,2):
        for k in range(-5,6):
            for l in range(-5,6):
                if k==l==0:continue
                # Exact integer separation before taking logs (no float cancellation).
                a=q**max(k,0)*p**max(l,0); b=q**max(-k,0)*p**max(-l,0)
                assert a!=b and max(a,b)<=2**(5*max(r,s)) if k*l<=0 else a!=b
                freq+=1
        for c,h in ((1,1),(9,1),(1,2)):
            if gcd(c,r*s*p*q)!=1 or (r-1)%(4*h) or (s-1)%(4*h):continue
            C,D=good(r,p,c,h),good(s,q,c,h)
            for A,B in ((1,1000),(77,2000),(5000,15000),(20000,35000)):
                a,b=phase_intervals(p,c,h,A,B),phase_intervals(q,c,h,A,B)
                check_weighted(A,B,intersection(a,b),lambda t: t%2 and t%r in C and t%s in D and band(c*t**(2*h),p) and band(c*t**(2*h),q),len(C)*len(D)/(2*r*s),2*r*s,h)
                window+=1
    print(f'complement tables={counts}, exact integer frequency checks={freq}, weighted-window checks={window}, full-degree modular resultant checks={full}')

if __name__=='__main__': main()
