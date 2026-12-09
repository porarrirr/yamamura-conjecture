from math import prod
from sympy import Poly, Symbol, gcd, cyclotomic_poly, divisors, primerange, n_order
X=Symbol('X')

def poly(cs,p):
    return Poly.from_list(list(reversed(cs)),X,modulus=p)

def check(n,L,p):
    M=n//L
    poles={(-r)%p for r in range(1,L)}|{(n-r)%p for r in range(1,L)}
    D=len(poles)
    assert D==L-1+min(p-n,L-1)
    B=poly([pow(prod((L*h-a)%p for a in poles)%p,-1,p) for h in range(M)],p)
    G=poly([1]*M,p)
    direct=G
    for r in range(1,L):
        for cs in ([pow(L*h+r,-1,p) for h in range(M)], [pow(n-L*h-r,-1,p) for h in range(M)]):
            direct=gcd(direct,poly(cs,p))
    via=G
    deriv=B
    for _ in range(D+1):
        via=gcd(via,deriv)
        deriv=deriv.diff()
    assert via==direct
    assert gcd(via,deriv).degree()==0
    assert (D+1)*direct.degree()<=M-1
    zero=1+pow(n,-1,p)
    both=gcd(direct,poly([zero]+[pow(L*h,-1,p) for h in range(1,M)],p))
    both=gcd(both,poly([zero]+[pow(n-L*h,-1,p) for h in range(1,M)],p))
    F=poly([1]+[pow(k,-1,p) for k in range(1,n+1)],p)
    R=poly([pow(n-k,-1,p) if k<n else 1 for k in range(n+1)],p)
    lifted=Poly(both.as_expr().subs(X,X**L),X,modulus=p)
    assert F.rem(lifted).is_zero and R.rem(lifted).is_zero
    return direct.degree()>0,both.degree()>0,p-n<L-1

if __name__=='__main__':
    total=hits=full=collisions=0
    for n in range(4,81):
        for L in divisors(n)[1:-1]:
            for p in list(primerange(n+1,n+40))[:4]:
                a,b,c=check(n,L,p)
                total+=1;hits+=a;full+=b;collisions+=c
    print('modular checks, relaxed hits, full hits, pole collision cases:',total,hits,full,collisions)
    n,p,L=441,467,7; M=n//L
    b=int(n_order(p,M)); o=int(n_order(p,n))
    assert o==L*b and pow(p,o//2,n)==n-1
    assert b*(L+1)<=M and b*(2*L-1)>M-1
    assert [(l,int(n_order(p,n//l))) for l in divisors(n)[1:-1] if o==l*int(n_order(p,n//l))]==[(7,6)]
    F=poly([1]+[pow(k,-1,p) for k in range(1,n+1)],p)
    phi=Poly(cyclotomic_poly(n,X),X,modulus=p)
    assert gcd(F,phi).degree()==0
    print('strict square-degree exclusion:',n,p,L,M,b,o)
