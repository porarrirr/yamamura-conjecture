from math import prod
from sympy import Poly, Symbol, divisors, primerange, legendre_symbol, cyclotomic_poly
from bisect import bisect_right

x=Symbol('x')

def direct(n,p,d=None):
    # Build the true p-integral polynomial p F_n coefficient by coefficient.
    coeff=[p%p]
    for k in range(1,n+1):
        a,b=p,k
        if b%p==0: a//=p; b//=p
        coeff.append(a*pow(b,-1,p)%p)
    A=Poly.from_list(coeff[::-1],x,modulus=p)
    G=Poly.from_list([1]*n,x,modulus=p) if d is None else Poly(cyclotomic_poly(d,x),x,modulus=p)
    return int(G.resultant(A))%p

def full_aux(n,p):
    return (pow(2,n,p)+1)*pow(3,-1,p)%p

def main():
    roots=range(5,202,2)
    primes=list(primerange(5,202**2//2+1))
    pairs=singular=hard=0
    for s in roots:
        n=s*s
        ds=divisors(n)[1:]
        groups={}
        for p in primes[bisect_right(primes,n//3):bisect_right(primes,n//2)]:
            pairs+=1
            if full_aux(n,p):continue
            singular+=1
            order=next(d for d in ds if pow(-2,d,p)==1)
            assert (p-1)%(2*order)==0
            assert all(pow(-2,d,p)!=1 for d in ds if d<order)
            groups.setdefault(order,[]).append(p)
        for d,ps in groups.items():
            assert (2**d+1)%prod(ps)==0
            assert len(ps)<=(n//2-1)//(2*d)-(n//3-1)//(2*d)
        # Exact hard-quarter test, not used as a coverage claim.
        k=n.bit_length()-1
        if 3*2**k<=2*n and 4*n<7*2**k:hard+=1
    checks=0
    for n in (25,49,81,121,225,441):
        for p in list(primerange(n//3+1,n//2+1))[:5]:
            u=direct(n,p)
            b=full_aux(n,p)
            assert u==0 if b==0 else int(legendre_symbol(u,p))==int(legendre_symbol(b,p))!=0
            checks+=1
            for d in divisors(n)[1:]:
                u=direct(n,p,d)
                b=int(cyclotomic_poly(2*d,x).subs(x,2))%p
                assert u==0 if b==0 else int(legendre_symbol(u,p))==int(legendre_symbol(b,p))!=0
                checks+=1
    print(f'PASS: {len(roots)} square degrees ({hard} hard), {pairs} prime-band pairs, {singular} singular pairs, {checks} independent full/individual resultant controls')

if __name__=='__main__':main()
