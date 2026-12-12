#!/usr/bin/env python3
"""Exact quadratic content fixtures; helper is pinned in the strategy note."""
from argparse import ArgumentParser
from functools import reduce
from math import lcm
from flint import fmpz, fmpz_poly, nmod_poly
from sympy import jacobi_symbol, primitive_root, isprime
from check_q79_relative_base import Packet, folded, relative_constant_channel

def modpower(product,q):
    # Quotient by Phi_q and then choose exponent-zero coordinate zero.
    c=product.coeffs()+[0]*(q-product.length())
    k=c[0]
    c=[v-k for v in c]
    assert all(c[i]==c[1 if pow(i,(q-1)//2,q)==1 else q-1] for i in range(1,q))
    # eta0+eta1=-1 and eta0 is the sum on the square coset.
    return -c[q-1],c[1]-c[q-1]

def mul(a,b,q):
    c,d=a; e,f=b; t=(q+1)//4
    return c*e-t*d*f,c*f+d*e-d*f

def norm(a,q):
    c,d=a; t=(q+1)//4
    return c*c-c*d+t*d*d

def quadproduct(q,e,verbose=False):
    assert isprime(q) and q%4==3 and e>=1
    n=q**(2*e); L=lcm(*range(1,n+1))
    C=(fmpz(1),fmpz(0)); parts=[]
    for i in range(1,2*e+1):
        d=q**i; R=Packet(d)
        a=R.reduce(folded(n,d,L))
        while d>q:
            a,_=relative_constant_channel(R,(a,fmpz_poly()),q)
            d//=q; R=Packet(d)
        g=int(primitive_root(q))
        z,_=R.orbit((a,fmpz_poly()),pow(g,2,q),(q-1)//2)
        c=modpower(z,q)
        C=mul(C,c,q)
        parts.append(c)
        if verbose: print('relative factor',q**i,'coordinate bits',
                          max(v.bit_length() for v in c),flush=True)
    assert norm(C,q)==reduce(lambda a,b:a*b,(norm(c,q) for c in parts),fmpz(1))
    return C

def split_direct(q,e,C):
    # Independent modular product over both full geometric quadratic cosets.
    n=q**(2*e); L=lcm(*range(1,n+1)); rows=0
    for k in range(2,2000,2):
        p=k*n+1
        if not isprime(p):
            continue
        r=pow(int(primitive_root(p)),k,p)
        y=pow(r,n//q,p)
        eta=sum(pow(y,j,p) for j in range(1,q)
                if pow(j,(q-1)//2,q)==1)%p
        etabar=(-1-eta)%p
        A=nmod_poly([L%p]+[(L//j)%p for j in range(1,n+1)],p)
        a,b=C
        prod=[1,1]
        x=r
        for j in range(1,n):
            u=j
            while u%q==0:
                u//=q
            coset=0 if pow(u,(q-1)//2,q)==1 else 1
            prod[coset]=prod[coset]*int(A(x))%p
            x=x*r%p
        assert x==1
        assert prod==[int((a+b*eta)%p),int((a+b*etabar)%p)]
        print('split direct',p,prod,flush=True)
        rows+=1
        if rows==2:
            return
    assert False, 'not enough split primes'

def check(q,e,verbose=False):
    n=q**(2*e); k=n.bit_length()-1
    C=quadproduct(q,e,verbose)
    a,b=C
    c=int(a.gcd(b))
    W=norm(C,q)
    assert c%2 and c%q and W>0
    # At the q-prime eta=-1/2; the residue is square and nonzero.
    assert pow((int(a)-int(b)*pow(2,-1,q))%q,(q-1)//2,q)==1
    upper=(3*(1<<k)<=2*n)
    if upper:
        m=(fmpz(1),fmpz(0))
        if q==3:
            # Exponents of the global root-of-unity monomial N(x^(2^k)).
            exponent=0
            for i in range(1,2*e+1):
                d=3**i
                s=sum(range(1,d,3))
                assert s%(d//3)==0
                exponent+= (s//(d//3))*pow(2,k,3)
            m=[(fmpz(1),fmpz(0)),(fmpz(0),fmpz(1)),(fmpz(-1),fmpz(-1))][exponent%3]
        # Test C ≡ -M in the integral basis modulo 4.
        assert all((x+y)%4==0 for x,y in zip(C,m)),(q,e,C,m)
    jac=int(jacobi_symbol(q,c))
    assert not (upper and jac==1 and W.is_square())
    status='Q3' if 6*(1<<k)<=4*n<7*(1<<k) else 'other'
    print(q,e,n,status,'upper-half',upper,'content',c if c.bit_length()<200 else
          f'{c.bit_length()} bits','Jacobi(q/c)',jac,'norm square',W.is_square(),flush=True)
    if verbose or n==49:
        split_direct(q,e,C)
    return upper,jac,c

if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--q59',action='store_true')
    args=parser.parse_args()
    for q,e in ((3,1),(3,2),(3,3),(7,1),(11,1),(19,1),(23,1),(31,1),(43,1),(47,1)):
        check(q,e)
    if args.q59:
        check(59,1,True)
