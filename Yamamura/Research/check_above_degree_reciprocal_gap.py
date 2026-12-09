from math import lcm, isqrt, prod
import sympy as S
from sympy import Poly, symbols, primerange
x=symbols('x')

def P(r):
    L=lcm(*range(1,r)); c=[0]*(r+1); c[0]=c[-1]=L
    for j in range(1,r): c[j]+=L//j; c[r-j]+=L//j
    return Poly.from_list(c[::-1],x,domain=S.ZZ)

def powmod(a,n,b):
    u=Poly(1,x,domain=b.domain)
    while n:
        if n&1: u=(u*a).rem(b)
        a=(a*a).rem(b); n//=2
    return u

def dynamic_certificate(r):
    b=P(r).set_domain(S.QQ); z=Poly(x,x,domain=S.QQ)
    t=powmod(z,r,b); u=Poly(0,x,domain=S.QQ)
    for c in b.all_coeffs(): u=(u*t+c).rem(b)
    R=b.resultant(u)
    assert R!=0,r
    num,den=map(int,R.as_numer_denom())
    return abs(num),den

def exact_small_gaps():
    factors={2:[2]*4,4:[2]*15+[17]*2+[53]*2,
             6:[13,97,197,349,467,7109,59263,115757,2436241987]*2}
    for r,fac in factors.items():
        a,_=dynamic_certificate(r)
        assert prod(fac)==a
        for p in set(fac):
            assert p>=2 and all(p%k for k in range(2,isqrt(p)+1))
            if p<=r: continue
            n=p-r; B=P(r).set_modulus(p); z=Poly(x,x,modulus=p)
            g=B.gcd(powmod(z,n,B)-1)
            h=g.gcd(z-1)
            g=g.exquo(h)
            if g.degree()>0:
                assert (r,p) in {(6,97),(6,349)}
                f=Poly(0,x,modulus=p)
                for k in range(n,0,-1): f=(f*z+pow(k,-1,p)).rem(g)
                f=(f*z+1).rem(g)
                assert g.gcd(f).degree()==0
                print('remaining candidate',r,p,g.as_expr(),f.as_expr())
    print('all exact small-gap exceptional primes excluded')

def main():
    import sys
    maxr=int(sys.argv[1]) if len(sys.argv)>1 else 12
    pmax=int(sys.argv[2]) if len(sys.argv)>2 else 101
    cert={r:dynamic_certificate(r) for r in range(2,maxr+1,2)}
    for r,(a,b) in cert.items():
        print('gap',r,'numerator_bits',a.bit_length(),'denominator_bits',b.bit_length(),flush=True)
    controls=0; collisions=[]
    for p in primerange(5,pmax+1):
        p=int(p)
        for r in cert:
            n=p-r
            if n<3: continue
            g=Poly.from_list([1]*n,x,modulus=p)
            f=Poly.from_list([pow(k,-1,p) for k in range(n,0,-1)]+[1],x,modulus=p)
            rev=Poly.from_list(f.all_coeffs()[::-1],x,modulus=p)
            b=P(r).set_modulus(p); L=int(b.LC())%p
            assert (L*(f+Poly(x**r,x,modulus=p)*rev)-b).rem(g).is_zero,(p,r)
            h=g.gcd(f).gcd(rev)
            if h.degree()>0:
                assert cert[r][0]%p==0,(p,r,h)
                collisions.append((p,n,r,h.degree()))
            controls+=1
    print('identity and gcd controls',controls,'collisions',collisions)
    checks=0
    for r in range(2,maxr+1,2):
        b=P(r)
        for d in range(1,2*r+2,2):
            assert b.gcd(Poly(S.cyclotomic_poly(d,x),x)).degree()==0,(r,d)
            checks+=1
    print('cyclotomic gcd controls',checks)
    exact_small_gaps()
if __name__=='__main__': main()
