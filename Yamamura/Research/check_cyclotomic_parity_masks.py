#!/usr/bin/env python3
"""Finite checks of norm masks and exact harmonic-resultant controls."""
from argparse import ArgumentParser
from math import gcd, isqrt, lcm
from flint import fmpz_poly, fq_default_ctx, nmod_poly
from sympy import divisors, isprime, jacobi_symbol, n_order, primerange

def char(x, p):
    v = pow(x % p, (p-1)//2, p)
    return -1 if v == p-1 else v

def phi_value(q, t, p):
    return q % p if t == 1 else (1-pow(t,q,p))*pow(1-t,-1,p)%p

def witness(q, p):
    k, Q = 1, p
    while Q <= q:
        k, Q = k+1, Q*p
    if k == 1:
        return k, next(t for t in range(p) if char(phi_value(q,t,p),p)==-1)
    F = fq_default_ctx(p,k,'a')
    for i in range(Q):
        t = F([(i//p**j)%p for j in range(k)])
        value = F(q) if t == F.one() else (F.one()-t**q)/(F.one()-t)
        if not value.is_zero() and not value.is_square():
            assert int(value.norm()) in range(p)
            assert char(int(value.norm()),p)==-1
            return k, i
    raise AssertionError((q,p))

def phi_q_power(q,e):
    step=q**(e-1)
    return fmpz_poly([int(i%step==0) for i in range((q-1)*step+1)])

def actual(q):
    n=q*q
    L=lcm(*range(1,n+1))
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    R=[int(phi_q_power(q,e).resultant(A)) for e in (1,2)]
    W=R[0]*R[1]
    assert W>0 and gcd(W,2*q)==1 and isqrt(W)**2!=W
    for u in range(1,129):
        D=int(phi_q_power(q,1).resultant(fmpz_poly([1,-8*u])))
        assert D%8==1 and D>0
        if gcd(D,W)==1 and jacobi_symbol(W,D)==-1:
            assert jacobi_symbol(D,W)==-1
            return q, u, D, [(r.bit_length(),int(jacobi_symbol(r,D))) for r in R]
    raise AssertionError(q)

def blind_contact_scan(qmax):
    checked = eligible = contacts = 0
    for q in primerange(3,qmax+1):
        n = q*q
        for d in divisors(q-1):
            p = d+1
            if p in (2,q) or not isprime(p) or char(q,p)!=1:
                continue
            r = p
            while r*p <= n:
                r *= p
            b = n//r
            checked += 1
            if b <= 1 or n_order(p,q) > b-1:
                continue
            eligible += 1
            f = nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
            x = nmod_poly([0,1],p)
            gcd1 = f.gcd(x.pow_mod(q,f)-1)
            gcd2 = f.gcd(x.pow_mod(n,f)-1)
            d1 = gcd1.degree()-int(f(1)==0)
            d2 = gcd2.degree()-gcd1.degree()
            if d1 or d2:
                print("blind contact (q,p,b,d1,d2):",q,p,b,d1,d2)
                contacts += 1
    print("blind candidates, order-eligible, actual contacts:",checked,eligible,contacts)

def main():
    parser = ArgumentParser()
    parser.add_argument("--blind-contact-max",type=int,default=50000)
    args = parser.parse_args()
    ps=list(primerange(3,104))
    checked={}
    for q in ps:
        for p in ps:
            if p==q:
                continue
            negative=any(char(phi_value(q,t,p),p)==-1 for t in range(p))
            assert negative == (q%(p-1)!=1 or char(q,p)!=1)
            k,_=witness(q,p)
            checked[k]=checked.get(k,0)+1
    print('field checks by degree:', sorted(checked.items()))
    for q in (3,5,7,11,13):
        print('actual (q,u,D,[(bits,sign),...]):',actual(q))
    blind_contact_scan(args.blind_contact_max)

if __name__=='__main__':
    main()
