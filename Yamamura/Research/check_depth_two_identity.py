"""Exact depth-two harmonic and tame-resultant certificates; Python/SymPy."""
from math import comb, isqrt
from sympy import Poly, symbols, gcd

# p, m, h, leading digit, H_m/p^2 mod p, tame resultant, local unit
CASES = [
    (433, 17791676830924374721630771744271352293524027372510757550456420852609526321, 27, 116, 369, 310, 351),
    (83, 45003341974205589504520903594744563757566809845710741787, 28, 82, 3, 69, 36),
]

def unit_sum(n, p, k):
    mod = p**k
    B, r = divmod(n, p)
    T = []
    for i in range(k):
        numerator = B**(i+1)-sum(comb(i+1,j)*T[j] for j in range(i))
        assert numerator % (i+1) == 0
        T.append(numerator//(i+1))
    acc = 0
    for i in range(k):
        v = sum(pow(j,-i-1,mod) for j in range(1,p))
        w = sum(pow(j,-i-1,mod) for j in range(1,r+1))
        acc = (acc+(-p)**i*(T[i]*v+B**i*w)) % mod
    return acc

def harmonic_scaled(m,p,h,k):
    mod=p**(h+k)
    return sum(p**(h-j)*unit_sum(m//p**j,p,k+j) for j in range(h+1)) % mod

def power_mod(a,e,f):
    v=Poly(1,a.gen,modulus=f.get_modulus())
    while e:
        if e&1: v=(v*a)%f
        e//=2
        if e: a=(a*a)%f
    return v

def tame_resultant(m,p,b):
    x=symbols('x')
    f=Poly(sum(pow(j,-1,p)*x**(j-1) for j in range(1,b+1)),x,modulus=p)
    X=Poly(x,x,modulus=p)
    one=Poly(1,x,modulus=p)
    v=one; w=Poly(0,x,modulus=p)
    # (v,w)=(X^e,1+...+X^(e-1)) mod f
    for bit in bin(m)[2:]:
        w=(w*(one+v))%f; v=(v*v)%f
        if bit=='1': w=(w+v)%f; v=(v*X)%f
    # Independent power computation modulo (X-1)f allows exact division.
    alt, rem=(power_mod(X,m,(X-one)*f)-one).div(X-one)
    assert rem.is_zero and alt%f==w
    assert gcd(f,w)==one
    return int(f.resultant(w))*pow(int(f.LC())%p,m-1-w.degree(),p)%p

def main():
    checks=0
    for p in (5,7,83,233,433):
        for n in (0,1,p-1,p,p+1,2*p+7):
            for k in (1,2,3):
                assert unit_sum(n,p,k)==sum(pow(j,-1,p**k) for j in range(1,n+1) if j%p)%p**k
                checks+=1
    print('direct unit sum checks',checks)
    for p,m,h,b,c,R,u in CASES:
        assert all(p%d for d in range(2,isqrt(p)+1)) and p>=5
        assert m%2 and m%p and p**h<=m<p**(h+1) and m//p**h==b
        H=harmonic_scaled(m,p,h,3)
        assert H==c*p**(h+2) and c not in (0,p-1)
        assert tame_resultant(m,p,b)==R!=0
        assert m*R%p==u and pow(u,(p-1)//2,p)==1
        # Sign for a odd: n=1 mod4; even a use signed unit if needed.
        assert (m*p)%4==1
        print(p,'h,b,c,R,u:',h,b,c,R,u,'a=1 odd valuation; a>=2 parity=(a+1)%2; odd a>=3 local square',flush=True)
    print('PASS')
if __name__=='__main__': main()
