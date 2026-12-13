#!/usr/bin/env python3
"""Check cubic-order primes missed by every linear norm mask, without a q cutoff."""
import argparse
from math import prod
from flint import fmpz, nmod_poly
from sympy import divisors, isprime, primerange, resultant, symbols

def check(limit):
    candidate = tested = contact_count = 0
    last = 0
    for p in primerange(13, limit+1):
        if p % 12 != 1:
            continue
        q = (p*p+p+1)//3
        if not isprime(q):
            continue
        candidate += 1
        last = max(last,q)
        assert q>p and pow(p,3,q)==1 and pow(p,3,q*q)!=1
        assert (q-1)%(p-1)==0 and pow(q,(p-1)//2,p)==1
        assert p**3<=q*q<p**4
        b=(p+2)//9
        assert b==q*q//p**3
        if b<=3:
            continue
        tested += 1
        inv=[0,1]+[0]*(b-1)
        for i in range(2,b+1):
            inv[i]=-(p//i)*inv[p%i]%p
        h=nmod_poly(inv[1:],p)
        x=nmod_poly([0,1],p)
        g=h.gcd(x.pow_mod(q,h)-1)
        nontrivial=g.degree()-int(g(1)==0)
        if nontrivial:
            contact_count+=1
            print(f"lower contact: p={p} q={q} b={b} contact degree={nontrivial}",flush=True)
    return candidate,tested,contact_count,last

def boundary_controls():
    x = symbols("x")
    S = lambda n: sum(x**j for j in range(n))
    r = [[abs(int(resultant(S(2*k+1), 2*S(k)+x**j, x)))
          for j in range(k)] for k in (2,3)]
    assert r == [[55,55],[301,49,301]]
    for k, rr in zip((2,3),r):
        for p in primerange(2*k+5,31):
            assert all(v % (2*sum(p**i for i in range(k))+p**j)
                       for j,v in enumerate(rr))
    print(f"boundary resultants: {r}")

def small_prime_scan(limit):
    all_count = [0]*6
    for p in primerange(3, limit+1):
        for f in range(3, p-3, 2):
            all_count[0] += 1
            values = {1:p-1}
            for d in divisors(f)[1:]:
                values[d] = (p**d-1)//prod(v for e,v in values.items() if d%e==0)
            factors = fmpz(values[f]).factor()
            assert values[f]==prod(int(q)**e for q,e in factors)
            assert all(q.is_prime() for q,_ in factors)
            for Q,_ in factors:
                q = int(Q)
                if q<=p or q%(p-1)!=1 or pow(q,(p-1)//2,p)!=1:
                    continue
                if any(pow(p,f//r,q)==1 for r in primerange(3,f+1) if f%r==0):
                    continue
                assert pow(p,f,q)==1
                all_count[1] += 1
                n=q*q
                pe=p
                while pe*p<=n:
                    pe*=p
                b=n//pe
                if b<=f or (b==p-1 and 2*f+1>p-2):
                    continue
                if b==f+2 and sum(pow(b,j,p)*pow(j,-1,p) for j in range(1,b+1))%p:
                    continue
                all_count[2] += 1
                h=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
                x=nmod_poly([0,1],p)
                g=h.gcd(x.pow_mod(q,h)-1)
                if g.degree()>int(g(1)==0):
                    all_count[3] += 1
                    print("small-prime lower contact:", p,q,f,b)
                if pow(p,f,q*q)==1:
                    all_count[4] += 1
                    if h.gcd(x.pow_mod(n,h)-1).degree()>g.degree():
                        all_count[5] += 1
                        print("small-prime upper contact:", p,q,f,b)
    print(f"p≤{limit}: factorizations, possible pairs, lower gcds/contacts, upper gcds/contacts: {all_count}")

def large_direct_witness():
    q,p = 60000011,900002445000419
    j,n = 15000038,q*q
    assert isprime(q) and isprime(p)  # deterministic for these (< 2**64)
    m=1<<(n.bit_length()-1)
    assert 6*m<=4*n<7*m and p==j*q+1 and n//p==3
    trace = -3*pow(2,-1,p)%p
    def mul(a,b):
        x,y=a
        z,w=b
        return ((x*z-3*y*w)%p,(x*w+y*z+trace*y*w)%p)
    def norm(a):
        x,y=a
        return (x*x+trace*x*y+3*y*y)%p
    h=nmod_poly([3,-trace,1],p)
    x=nmod_poly([0,1],p)
    acc,base,e=(1,0),(0,1),n
    while e:
        if e&1:
            acc=mul(acc,base)
        e//=2
        base=mul(base,base)
    a,b=norm((acc[0]-1,acc[1])),norm((-1,1))
    assert (a,b)==(int(h.resultant(x.pow_mod(n,h)-1)), int(h.resultant(x-1)))
    z=a*b%p
    assert pow(z,(p-1)//2,p)==p-1
    print(f"direct witness: q={q}, p={p}, monic numerator/denominator norms={a},{b}, symbol numerator={z}")

def dyadic_height_obstruction():
    for q,p,z,expected in ((83,167,147,55),(239,479,105,259),(659,1319,168,41)):
        assert isprime(q) and isprime(p) and p==2*q+1 and p%8==7
        n=q*q
        m=1<<(n.bit_length()-1)
        assert 6*m<=4*n<7*m and p<n<p*p
        b=n//p
        assert b==(q-1)//2 and pow(p,q,q*q)==1 and p% (q*q)!=1
        x=nmod_poly([0,1],p)
        h=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
        g=h.gcd(x.pow_mod(q,h)-1)
        if g(1)==0:
            g=g//(x-1)
        assert g==x-z and z!=1 and pow(z,q,p)==1
        P=p*p
        lift=pow(z,p,P)
        assert pow(lift,q,P)==1
        a,power=p,1
        for j in range(1,n+1):
            power=power*lift%P
            c=(pow(j//p,-1,P) if j%p==0 else p*pow(j,-1,p))
            a=(a+power*c)%P
        assert a==p*expected
        assert pow(2,q,p)==1 and 2%p!=1
        print(f"positive powers of two blocked: q={q}, p={p}, lift={lift}, divided digit={expected}")

if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("--pmax",type=int,default=100_000)
    a.add_argument("--small-prime-max",type=int,default=43)
    v=a.parse_args()
    boundary_controls()
    large_direct_witness()
    dyadic_height_obstruction()
    small_prime_scan(v.small_prime_max)
    c=check(v.pmax)
    print(f"p≤{v.pmax}: prime pairs={c[0]}, nontrivial gcds tested={c[1]}, contacts={c[2]}, largest q={c[3]}")
