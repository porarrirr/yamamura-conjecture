"""Exact standalone checks; no search coverage or universal assertion from tests."""
from math import gcd, lcm, isqrt
import sympy as sp

X = sp.Symbol('x')

def oddpart(a):
    while a % 2 == 0:
        a //= 2
    return a

def vp(a, p):
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k

def strip(a, p):
    return a // p**vp(a, p)

def H_for(n):
    return lcm(*(oddpart(int(q)-1) for q in sp.factorint(n)))

def defect(c, p, H):
    c = strip(c, p)
    return c // gcd(c, pow(p, H, c)-1) if c > 1 else 1

def power_mod(base, k, mod):
    out = sp.Poly(1, X, modulus=mod.get_modulus())
    while k:
        if k & 1:
            out = (out*base) % mod
        base = (base*base) % mod
        k //= 2
    return out

def band(n,p):
    P=1
    while P*p <= n:
        P*=p
    return P,n//P

# Independent full polynomial reduction in small odd square degrees;
# test every actual common-root incidence (including p|n).
count=hits=odd_f_hits=ramified_hits=0
for n in (9,25,49,81,225):
    H=H_for(n)
    for p0 in list(sp.primerange(3, min(n,40)+1)) + list(sp.primerange(n+1,n+35)):
        p=int(p0)
        P,m=band(n,p)
        A=sp.Poly((1 if P==1 else 0)+sum(pow(i,-1,p)*X**i for i in range(1,m+1)),X,modulus=p)
        for d0 in sp.divisors(n)[1:]:
            d=int(d0);t=strip(d,p)
            if t==1: continue
            phi=sp.Poly(sp.cyclotomic_poly(t,X),X,modulus=p)
            count+=1
            if sp.gcd(A,phi).degree()==0: continue
            hits+=1
            f=int(sp.n_order(p,t))
            rad=int(sp.prod(sp.factorint(t)))
            B=int(sp.n_order(p,rad))
            J=t//gcd(t,pow(p,B,t)-1)
            assert f==B*J and J*(J+1)*B<=n
            if p<=n: assert f<=m-1
            if f%2==0: continue
            odd_f_hits+=1
            if d%p==0:ramified_hits+=1
            assert H%B==0
            for c0 in sp.divisors(d):
                c=int(c0);t0=strip(c,p)
                if t0==1: continue
                rad0=int(sp.prod(sp.factorint(t0)))
                assert pow(p,H,rad0)==1%rad0
                assert defect(c,p,H)<=isqrt(n)-1

# Hard mixed square beyond the finite prefix in PR #399.
# Use only the LOW block (conductors dividing N0), then use the theorem
# to exclude every upper conductor, without computing its norm.
n=7341576489; s=85683; q=13; p=157; h=6; a=4; N0=9*q**5
assert n==s*s==9*q**8 and sp.isprime(p) and sp.isprime(q)
k=n.bit_length()-1
assert 6*2**k<=4*n<7*2**k and s>61304
H=H_for(n); assert H==3
assert q**4<=s-1<q**5 and h-4==2
assert pow(p,H,q)==1 and pow(p,H,q*q)==131
assert defect(q**h,p,H)==q**5>s-1
P,m=band(n,p);assert P==p**4 and m==12
G=sp.Poly(sum(pow(i,-1,p)*X**(i-1) for i in range(1,m+1)),X,modulus=p)
rootpoly=power_mod(sp.Poly(X,X,modulus=p),N0,G)-1
assert sp.gcd(G,rootpoly).monic()==sp.Poly(X+57,X,modulus=p)
assert G.eval(1)%p!=0
z=100;zlift=pow(z,p,p*p)
assert zlift==3868 and pow(zlift,N0,p*p)==1 and sp.n_order(z,p)==39
# Independent direct denominator stratification, one loop over all nonzero
# terms at precision p^2. This is not the leading-polynomial gcd calculation.
M=p*p;v=0
for i in range(1,n//(P//p)+1):
    coefficient=pow(i//p,-1,M) if i%p==0 else p*pow(i,-1,M)
    v=(v+coefficient*pow(zlift,(P//p)*i,M))%M
assert v==6908==44*p
# The older quadratic test at q is genuinely silent on the low block.
T=sp.Poly(sum(pow(i,-1,q)*X**i for i in range(1,10)),X,modulus=q)
G9=sp.Poly(sum(X**i for i in range(9)),X,modulus=q)
assert T.eval(1)%q==4 and sp.gcd(T,G9).degree()==0
assert int(sp.resultant(G9,T))%q==1
print(f'PASS {count} small support cells, {hits} actual incidences, {odd_f_hits} odd-degree incidences ({ramified_hits} ramified)')
print(f'PASS hard n={n}, q={q}, p={p}: low gcd X+57, value {v}, upper defect {defect(q**h,p,H)}, q-local low unit 1')
