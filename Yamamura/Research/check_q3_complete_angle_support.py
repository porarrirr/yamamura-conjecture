#!/usr/bin/env python3
"""All-prime Q3 singleton support; unfactored stationary-root reconstruction."""
from argparse import ArgumentParser
from hashlib import sha256
from math import gcd, lcm
from time import monotonic
from flint import fmpz, fmpz_poly, nmod_poly
from sympy import divisors, isprime, primitive_root
from check_q79_relative_base import exact_norm_dual, folded, Packet

EXPECTED={
  3249: {3:(9290,4646),9:(27872,23229),19:(83615,78974),
         57:(167234,162594),171:(501698,497060),361:(1588709,1584072),
         1083:(3177418,3172782),3249:(9532254,9527619)},
  3481: {59:(290151,285154),3481:(17119012,17114021)},
}

def eval_mod(P,x,m):
    y=fmpz(0)
    for a in reversed(P.coeffs()):
        y=(y*x+a)%m
    return y

def singleton_root(n,d,L,W,J):
    B=folded(n,d,L)
    A,K=exact_norm_dual(d,B,fmpz_poly([1,-1]))
    assert A==W and W.gcd(J)==1
    r=(1-K*pow(J,-1,W))%W
    assert eval_mod(Packet(d).phi,r,W)==0 and eval_mod(B,r,W)==0
    ang=((1-r)%W).jacobi(W)
    v=int(r).to_bytes((r.bit_length()+7)//8,'little')
    print('unfactored root',n,d,r.bit_length(),sha256(v).hexdigest(),'angle',ang,flush=True)
    return K,ang

def norm_jets(n):
    L=lcm(*range(1,n+1)); vals={}
    for d in map(int,divisors(n)):
        if d==1:
            continue
        A=folded(n,d,L)
        W,J=exact_norm_dual(d,A,fmpz_poly([1]))
        assert W>1 and (W.bit_length(),J.bit_length())==EXPECTED[n][d]
        assert W.gcd(J)==1 and not W.is_square()
        assert gcd(int(W%(2*n)),2*n)==1
        for U,_ in vals.values():
            assert U.gcd(W)==1
        vals[d]=W,J
        print('actual packet',n,d,W.bit_length(),J.bit_length(),
              'G=1, nonsquare and cross coprime',flush=True)
    Q,R=fmpz(1),fmpz(0)
    for W,J in vals.values():
        Q,R=Q*W,R*W+Q*J
    assert Q.gcd(R)==1
    K=None
    if n==3249:
        K,ang=singleton_root(n,57,L,*vals[57])
        assert ang==-1
    check_direct(n,L,vals,K)
    return vals

def check_direct(n,L,vals,K):
    hits=0
    for a in range(2,2000,2):
        p=a*n+1
        if not isprime(p):
            continue
        x=pow(int(primitive_root(p)),a,p)
        z=x; D={d:[1,0,0] for d in vals}
        A=nmod_poly([L%p]+[(L//i)%p for i in range(1,n+1)],p)
        for j in range(1,n):
            d=n//gcd(n,j); y=int(A(z))
            W,J,C=D[d]
            D[d]=[W*y%p,(J*y+W)%p,(C*y+W*(1-z))%p]
            z=z*x%p
        assert z==1
        for d,(W,J) in vals.items():
            assert D[d][:2]==[int(W%p),int(J%p)]
        if K is not None:
            assert D[57][2]==int(K%p)
        print('direct split replay',n,p,flush=True)
        hits+=1
        if hits==2: return
    assert False

def small_support_screen(W,limit):
    # The singleton Frobenius root forces p==1 (mod 57).
    t=monotonic(); primes=0
    for k in range(2,(limit-1)//57+1,2):
        p=k*57+1
        if isprime(p):
            primes+=1
            assert W%p!=0, ('actual d=57 prime below screen',p)
    if limit==10**9:
        assert primes==1412035
    print('d=57 complete sieve',limit,primes,
          'seconds',round(monotonic()-t,2),flush=True)

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--only-degree',type=int,choices=sorted(EXPECTED))
    p.add_argument('--prime-limit',type=int,default=10**7)
    a=p.parse_args()
    assert 0<a.prime_limit<2**64
    for n in sorted(EXPECTED):
        if a.only_degree and a.only_degree!=n: continue
        v=norm_jets(n)
        if n==3249:
            small_support_screen(v[57][0],a.prime_limit)
