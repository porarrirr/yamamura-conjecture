"""Exact finite-field checks, Python 3 / SymPy. No floating-point arithmetic."""
from math import gcd
import sympy as S
from sympy.polys.rings import ring
from sympy.polys.domains import GF

# m, p, base exponent, odd root, root order bound, factor degrees
rows = [(6,11,10,415743,80525,[5]),
        (7,347,2,945,346,[1]*6),
        (5,587,2,1327,586,[1]*4),
        (5,1283,2,3051,1282,[1]*4)]

def geom(n,x,f):
    if n==0: return x.ring.one,x.ring.zero
    a,b=geom(n//2,x,f)
    aa=(a*a).rem(f); bb=(b+a*b).rem(f)
    if n%2: return (aa*x).rem(f),(bb+aa).rem(f)
    return aa,bb

checks=0
for m,p,b,t,L,degs in rows:
    assert S.isprime(p) and 1<m<p and t%2 and t%p
    assert (t*t+1)%L==0 and gcd(p,L)==1
    assert all(q==2 or q%4==1 for q in S.factorint(L)) and L%4
    R,x=ring('x',GF(p))
    h=sum(pow(j,-1,p)*x**(j-1) for j in range(1,m+1))
    h=h.monic()
    fs=h.factor_list()[1]
    assert sorted(g.degree() for g,a in fs for _ in range(a))==degs
    assert int(h.evaluate(x,1))%p!=0
    assert geom(L,x,h)[0]==R.one
    assert pow(m,(p-1)//2,p)==p-1
    for a in range(8):
        n=t*t*p**(2*a); e=b+2*a
        assert m*p**e<=n<(m+1)*p**e
        G=geom(n,x,h)[1]
        norm=int(h.resultant(G))%p
        assert norm==pow(m,-1,p), (m,p,a,n,norm)
        assert pow(norm,(p-1)//2,p)==p-1
        checks+=1
    print('m,p,b,t,L,degrees:',m,p,b,t,L,degs,'norm:',norm)
# Root-one exceptional case, m=3, p=11; h=(X-1)(X-3).
p,m=11,3; R,x=ring('x',GF(p))
h=sum(pow(j,-1,p)*x**(j-1) for j in range(1,m+1)).monic()
assert h.evaluate(x,1)==0 and h.diff(x).evaluate(x,1)!=0
for e in range(1,7):
    found=False
    for t in range(1, 3000, 2):
        n=t*t
        if 3*p**e<=n<4*p**e and n%5==4 and n%p:
            norm=int(h.resultant(geom(n,x,h)[1]))%p
            assert norm==(-n*pow(m,-1,p))%p
            assert pow(norm,(p-1)//2,p)==p-1
            print('root-one example:',m,p,e,t,n,norm);found=True;break
    if found:break
assert found
print('passed',checks,'tower checks + root-one example; SymPy',S.__version__)
