from math import gcd, isqrt, lcm, prod
from functools import lru_cache
import sympy as sp

x = sp.Symbol('x')
FACTORS8 = {2:40, 3:7, 5:3, 7:1, 13:1, 41:1, 101:1, 461:1,
            503:1, 1493:1, 2156111:1, 74827:1, 10823941762099:1,
            15695740259470181:1, 35533763805307607077333:1}
CERT = {
    2156111:(29,{2:1,5:1,11:1,17:1,1153:1}),
    10823941762099:(2,{2:1,3:1,17:2,53:1,479:1,245881:1}),
    245881:(14,{2:3,3:2,5:1,683:1}),
    15695740259470181:(2,{2:2,5:1,7:1,13:1,857161:1,10061159:1}),
    857161:(13,{2:3,3:2,5:1,2381:1}),
    10061159:(11,{2:1,733:1,6863:1}),
    35533763805307607077333:(2,{2:2,3:1,839:1,416957:1,8464605749557:1}),
    416957:(2,{2:2,104239:1}),
    104239:(6,{2:1,3:2,5791:1}),
    8464605749557:(2,{2:2,3:1,11:1,17:1,3772105949:1}),
    3772105949:(2,{2:2,13:1,19:1,401:1,9521:1}),
}

@lru_cache(None)
def prime_cert(p):
    if p <= 100000:
        return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))
    a, fac = CERT[p]
    return (prod(q**e for q,e in fac.items()) == p-1
            and all(prime_cert(q) for q in fac)
            and pow(a,p-1,p)==1
            and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fac))

def polys(r):
    L=lcm(*range(1,r)); h=r//2
    a=[L]+[L//j+L//(r-j) for j in range(1,r)]+[L]
    P=sp.Poly.from_list(a[::-1],x,domain=sp.ZZ)
    S=[sp.Poly(2,x),sp.Poly(x,x)]
    for j in range(2,r+1): S.append(S[1]*S[-1]-S[-2])
    T=sp.Poly(a[h],x)+sum((a[h+j]*S[j] for j in range(1,h+1)),sp.Poly(0,x))
    return P,T,S[r]

def power_x(e,f):
    a=sp.Poly(1,x,modulus=f.get_modulus()); b=sp.Poly(x,x,modulus=f.get_modulus())
    while e:
        if e&1: a=(a*b)%f
        b=(b*b)%f; e//=2
    return a

def v2(k): return (k&-k).bit_length()-1

for r in (8,16,32):
    P,T,S=polys(r)
    M=int(sp.resultant(T,T.compose(S)))
    assert M and abs(M)<2**(3*r**3//2)
    assert int(sp.resultant(P,P.compose(sp.Poly(x**r,x))))==M*M
    L=int(P.LC()); k=r.bit_length()-1
    vals=[v2(abs(int(P.nth(j))))-v2(L) for j in range(r+1)]
    assert vals==[0]+[k-2*v2(j) for j in range(1,r)]+[0]
    assert vals.index(min(vals))==r//2 and vals.count(min(vals))==1
    assert all(vals[j]+j>0 for j in range(1,r+1))
    print('gap',r,'trace resultant bits',abs(M).bit_length())
    if r==8:
        assert all(prime_cert(p) for p in FACTORS8)
        assert abs(M)==prod(p**e for p,e in FACTORS8.items())
        for p in FACTORS8:
            if p<=r: continue
            n=p-r; f=sp.Poly(P,x,modulus=p).monic()
            g=sp.gcd(f,power_x(n,f)-1).monic()
            if p==41:
                assert g==sp.Poly(x*x+x+1,x,modulus=p)
                F=sp.Poly(1+sum(pow(j,-1,p)*x**j for j in range(1,n+1)),x,modulus=p)
                assert F%g==sp.Poly(-14*x+13,x,modulus=p)
                assert sp.gcd(F,g).degree()==0
            elif p==503: assert g==sp.Poly(x-1,x,modulus=p)
            else: assert g.degree()==0
        print('r=8: complete factorization and all 11 eligible prime candidates checked')

checks=0
for r in (8,16,32):
    P,_,_=polys(r);L=int(P.LC())
    for p in list(sp.primerange(r+3,130)):
        n=p-r
        G=sp.Poly(sum(x**j for j in range(n)),x,modulus=p)
        F=sp.Poly(1+sum(pow(j,-1,p)*x**j for j in range(1,n+1)),x,modulus=p)
        Fstar=sp.Poly.from_list(list(reversed(F.all_coeffs())),x,modulus=p)
        # x^r F(1/x) = x^(r mod n) Fstar on nth roots.
        assert (F+sp.Poly(x**(r%n),x,modulus=p)*Fstar-sp.Poly(P,x,modulus=p)*pow(L,-1,p))%G==sp.Poly(0,x,modulus=p)
        C=sp.gcd(G,sp.gcd(F,Fstar))
        if C.degree()>0:
            assert (sp.Poly(P,x,modulus=p)%C).is_zero
            assert (sp.Poly(P,x,modulus=p).compose(sp.Poly(x**r,x,modulus=p))%C).is_zero
        checks+=1
print('PASS',checks,'direct finite-field reciprocal identities; no extrapolation from finite tests')
