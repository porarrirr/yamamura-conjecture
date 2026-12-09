#!/usr/bin/env python3
"""Exact bounded controls for minus-one primitive witnesses; SymPy 1.14.0."""
from math import isqrt, prod
from sympy import Poly, Symbol, cyclotomic_poly, factorint, isprime, primerange, n_order
import sys
x = Symbol('x')

def chi3(p):
    assert p > 3 and isprime(p)
    return -1 if p % 12 in (5, 7) else 1

def squarefree(d):
    return all(e == 1 for e in factorint(d).values())

def cyclo_checks(limit=101):
    controls = 0
    factored = 0
    exceptional = []
    for d in range(3, limit+1, 2):
        if not squarefree(d):
            continue
        c = int(cyclotomic_poly(d, x).subs(x, 2))
        assert c % 12 == 7
        P = max(factorint(d))
        exceptional_prime = P if n_order(2, P) == d//P else 1
        assert (c % P == 0) == (exceptional_prime == P)
        if exceptional_prime > 1:
            assert c % (P*P) != 0
        if d <= 45:
            fs = factorint(c)
            assert prod(p**a for p,a in fs.items()) == c
            assert all(isprime(p) for p in fs)
            primitive = [(p,a) for p,a in fs.items() if n_order(2,p) == d]
            assert all(p == exceptional_prime or n_order(2,p) == d for p in fs)
            expected = -1 if exceptional_prime == 1 else -chi3(exceptional_prime)
            assert prod(chi3(p)**a for p,a in primitive) == expected
            if expected == -1:
                assert any(chi3(p)==-1 and a%2 for p,a in primitive)
            if expected == 1:
                exceptional.append((d, exceptional_prime, fs))
            factored += 1
        controls += 1
    assert factorint(int(cyclotomic_poly(21,x).subs(x,2))) == {7:1,337:1}
    print('cyclotomic checks:', controls, 'complete factorizations:', factored, 'sign exceptions:', exceptional)

def hard(n):
    Q=1 << (n.bit_length()-1)
    return 6*Q <= 4*n < 7*Q

def scan(pmax, smax):
    minus = {}; plus = set(); triples = 0; ramified = 0; candidates = 0
    for p0 in primerange(5,pmax+1):
        p=int(p0)
        minus_ok = p%12 in (5,7)
        plus_ok = p%8 == 3
        if not (minus_ok or plus_ok):
            continue
        d=int(n_order(2,p))
        a = minus_ok and d%2==1 and d>1 and squarefree(d)
        b = plus_ok and d%2==0 and (d//2)%2==1 and d>2 and squarefree(d//2) and all(q%4==1 for q in factorint(d//2))
        if not (a or b):
            continue
        if a:
            assert p%24 in (7,17)
            candidates += 1
        q=p; e=1
        while 2*q<=smax*smax:
            lo=isqrt(2*q-1)+1; hi=min(smax,isqrt(3*q-1))
            if a:
                k=(lo+d-1)//d
                if k%2==0: k+=1
                for s in range(k*d,hi+1,2*d):
                    n=s*s
                    assert pow(2,n,p)==1 and pow(3,(p-1)//2,p)==p-1
                    minus.setdefault(s,[]).append((p,d,e))
                    triples+=1; ramified+=n%p==0
            if b:
                for s in range(lo|1,hi+1,2):
                    if (s*s+1)%d==0:
                        assert pow(2,s*s,p)==pow(2,-1,p)
                        plus.add(s)
            q*=p;e+=1
    print('scope:',pmax,smax,'eligible minus primes:',candidates,'minus triples:',triples,'distinct roots:',len(minus),'ramified triples:',ramified)
    hardroots={s for s in minus if hard(s*s)}
    exclusive=sorted(hardroots-plus)
    print('hard-quarter minus roots:',len(hardroots),'plus roots:',len(plus),'hard minus roots not hit by bounded plus route:',len(exclusive))
    print('first exclusive hard roots:',[(s,minus[s]) for s in exclusive[:10]])
    multi=sorted(minus,key=lambda s:len(minus[s]),reverse=True)
    print('max simultaneous:',[(s,minus[s]) for s in multi[:3]])
    if pmax>=200000 and smax>=100000:
        assert hard(42735**2) and len(minus[42735]) == 4
    assert isprime(127) and n_order(2,127)==7 and 2*127>49 and hard(49)
    assert 7 not in minus

def reduced_coefficients(n,p,e):
    q=p**e
    assert 2*q<=n<3*q and p>=5
    coeff=[0]*(n+1)
    coeff[0]=q%p
    for k in range(1,n+1):
        t=k;v=0
        while t%p==0: t//=p;v+=1
        assert v<=e
        coeff[k]=(p**(e-v)*pow(t,-1,p))%p
    return coeff

def resultant_controls():
    # Three full-degree modular resultants, including positive and negative controls.
    for s,p,e,sign in [(27,7,3,-1),(11,7,2,1),(33,23,2,1)]:
        n=s*s; q=p**e
        A=Poly.from_list(reduced_coefficients(n,p,e)[::-1],x,modulus=p)
        G=Poly.from_list([1]*n,x,modulus=p)
        R=int(G.resultant(A))%p
        expected=pow(pow(2,n-1,p),-1,p)*(pow(2,n,p)+1)*pow(3,-1,p)%p
        assert R==expected and pow(R,(p-1)//2,p)==sign%p
    # Exact coefficient reduction and a degree-two multiplication determinant.
    # Unlike the full-degree checks, this uses the proven Frobenius compression.
    tests=[(27,7,3),(81,7,4),(117,79,2),(225,151,2),(189,7,5),(525,7,6),(567,7,6)]
    ramified=0
    for s,p,e in tests:
        n=s*s; q=p**e
        coeff=reduced_coefficients(n,p,e)
        assert [(k,a) for k,a in enumerate(coeff) if a]==[(q,1),(2*q,pow(2,-1,p))]
        # Horner evaluate G_n in F_p[X]/(X²+2X).  For a+bX the
        # multiplication matrix is [[a,0],[b,a-2b]], so take determinant.
        a=b=0
        for _ in range(n): a,b=1,(a-2*b)%p
        det=a*(a-2*b)%p
        R=pow(det*pow(pow(2,n-1,p),-1,p)%p,q,p)
        expected=pow(pow(2,n-1,p),-1,p)*(pow(2,n,p)+1)*pow(3,-1,p)%p
        assert R==expected and pow(R,(p-1)//2,p)==p-1
        ramified+=n%p==0
    print('resultant controls: 3 full-degree,',len(tests),'coefficient + compressed determinant,',ramified,'ramified')

if __name__=='__main__':
    cyclo_checks()
    resultant_controls()
    scan(int(sys.argv[1]) if len(sys.argv)>1 else 20000,int(sys.argv[2]) if len(sys.argv)>2 else 10000)
