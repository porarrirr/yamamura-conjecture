import math
from functools import cache
import sympy as S
from sympy.polys.galoistools import gf_pow_mod, gf_gcd
from sympy.polys.domains import ZZ
X=S.Symbol('x')
@cache
def certified_factors(n):
    f={int(q):int(e) for q,e in S.factorint(n).items()}
    assert math.prod(q**e for q,e in f.items())==n
    for q in f: certify_prime(q)
    return f
@cache
def certify_prime(p):
    if p==2:return
    assert p>2 and p%2
    f=certified_factors(p-1)
    for a in range(2,p):
        if pow(a,p-1,p)==1 and all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in f):return
    raise AssertionError(p)
def pol(m):
    L=math.lcm(*range(1,m+1));return S.Poly(sum(L//(j+1)*X**j for j in range(m)),X)
def order2(p,b):
    def mul(u,v):
        a,c=u;d,e=v;return ((a*d-c*e)%p,(a*e+c*d-b*c*e)%p)
    def xp(n):
        a=(1,0);x=(0,1)
        while n:
            if n&1:a=mul(a,x)
            x=mul(x,x);n//=2
        return a
    n=p+1;assert xp(n)==(1,0)
    for q in certified_factors(n):
        while n%q==0 and xp(n//q)==(1,0):n//=q
    assert xp(n)==(1,0) and all(xp(n//q)!=(1,0) for q in certified_factors(n))
    return n
expected={(5,11,3),(6,19,5),(7,17,9),(10,11,3)}
found=set(); rows=[]; pairs=0
for m in range(2,11):
    P=pol(m); R=S.Poly.from_list(list(reversed(P.all_coeffs())),X)
    a=int(P.eval(1)*P.eval(-1)); z=int(S.resultant(P,R));assert z%a==0
    w=math.isqrt(abs(z//a));assert w*w==abs(z//a) and w>0
    for p in certified_factors(w):
        if p<=m:continue
        pairs+=1;g=S.gcd(S.Poly(P,X,modulus=p),S.Poly(R,X,modulus=p)).monic()
        _,fs=S.factor_list(g);prod=S.Poly(1,X,modulus=p)
        for f,e in fs:
            prod*=f**e;assert f.degree() in (1,2)
            if f.degree()==1:continue
            _,b,c=map(int,f.all_coeffs());assert pow((b*b-4*c)%p,(p-1)//2,p)==p-1
            if c%p!=1:continue
            h=order2(p,b); rows.append((m,p,h))
            if h%2 and len(certified_factors(h))==1:found.add((m,p,h))
        assert prod==g
assert found==expected,(found,expected)
# Every exceptional triple is incompatible with ell^2 in the given band.
for m,p,h in found:
    ell=next(iter(certified_factors(h)));n=ell*ell
    if n<p:continue
    q=p
    while q*p<=n:q*=p
    assert n//q!=m or n%h!=0
# Independent direct finite-field power/gcd controls, not used for the proof.
checks=0
for ell in list(S.primerange(3,500)):
    n=ell*ell;odd=ell-1
    while odd%2==0:odd//=2
    for p in list(S.primerange(3,min(n+1,150))):
        if p==ell or pow(p,odd,ell)==1:continue
        q=p
        while q*p<=n:q*=p
        m=n//q
        if m>10:continue
        f=[int(c)%p for c in pol(m).all_coeffs()]
        if len(f)==1:continue
        g=gf_pow_mod([1,0],n,f,p,ZZ)
        if not g:g=[0]
        g[-1]=(g[-1]-1)%p
        while g and g[0]==0:g.pop(0)
        # x=1 may divide P; it is not a zero of G_n.
        d=gf_gcd(f,g,p,ZZ)
        while len(d)>1 and sum(d)%p==0:
            from sympy.polys.galoistools import gf_quo
            d=gf_quo(d,[1,p-1],p,ZZ)
        assert len(d)==1,(ell,p,m,d)
        checks+=1
print('reciprocal candidate pairs:',pairs,'quadratic orders:',rows)
print('odd prime-power exceptions:',sorted(found),'direct controls:',checks,'certified primes:',certify_prime.cache_info().currsize)
