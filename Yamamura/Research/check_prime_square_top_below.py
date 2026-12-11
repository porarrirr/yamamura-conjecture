"""Below-degree prime-square top-orbit capacity and saturated-band search."""
from argparse import ArgumentParser
from math import gcd
from fractions import Fraction
from flint import nmod_poly
from sympy import isprime, primerange, primitive_root, integer_nthroot, factorint
from check_prime_square_top_angular import strict, mark


def geom(x, q, H, p):
    power, summ = nmod_poly([1],p),nmod_poly([],p)
    for bit in bin(q)[2:]:
        summ = (summ+power*summ)%H
        power = (power*power)%H
        if bit=="1":
            summ = (summ+power)%H
            power = (power*x)%H
    return summ


def test_top(q,p,b):
    H=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    if b<=1:
        return nmod_poly([1],p)
    X=nmod_poly([0,1],p)
    T=X.pow_mod(q,H)
    return geom(T,q,H,p).gcd(H)


def ordodd(p,q):
    n=q*q
    if pow(p,(q-1)//2,n)!=1:
        return 0
    f=(q-1)//2
    for ell in factorint(f):
        while f%ell==0 and pow(p,f//ell,n)==1:
            f//=ell
    return f


def saturated(limit):
    eligible,ramif_tests,gcd_runs=0,0,0
    for q in primerange(7,limit+1):
        n=q*q
        if q%4!=3 or not strict(n):
            continue
        for a in range(2,n.bit_length()):
            p=int(integer_nthroot(n,a+1)[0])+1
            if p<5:
                break
            if p%4!=3 or not ((p-1)*p**a<=n<p**(a+1)) or not isprime(p):
                continue
            eligible+=1
            f=ordodd(p,q)
            if not f:
                continue
            ramif_tests+=1
            if 2*f > p-2:
                continue
            gcd_runs+=1
            g=test_top(q,p,p-1)
            print("saturated exact",q,p,a,f,g.degree(),flush=True)
    return eligible,ramif_tests,gcd_runs


def below(limit):
    primes=rows=gcd_runs=0
    for q in primerange(7,limit+1):
        n=q*q
        if q%4!=3 or not strict(n):
            continue
        primes+=1
        g=pow(int(primitive_root(q)),2,q)
        r=g
        for i in range(1,(q-1)//2):
            f=((q-1)//2)//gcd(i,(q-1)//2)
            p=pow(r,q,n)
            r=r*g%q
            if p%4!=3 or p<5 or p*(2*f+2)>n:
                continue
            Q=p
            while Q*p<=n:
                Q*=p
            b=n//Q
            if b<2*f+2 or not isprime(p):
                continue
            rows+=1
            g0=test_top(q,p,b)
            gcd_runs+=1
            if g0.degree()>0:
                print("below actual upper",q,p,b,f,g0.degree(),flush=True)
    return primes,rows,gcd_runs

def exact_factor(value, fs):
    from math import prod
    assert prod(fs) == abs(value)
    for v in fs:
        if v == 29398310846207096903147:
            # Pocklington with a single prime factor > sqrt(v).
            u = 270310241549
            assert isprime(u) and u*u > v and (v-1)%u==0
            assert pow(2,v-1,v)==1 and gcd(pow(2,(v-1)//u,v)-1,v)==1
        else:
            assert v < 1<<64 and isprime(v)


def h_boundary(f, r):
    b=r*f+2
    x=(-1)**(r*f+1)*b
    return sum((Fraction(x**(j-1),j) for j in range(1,b+1)),Fraction(0))


def boundary_checks():
    rows={
        3:[13,151,4091],
        5:[13,641,524490821],
        7:[17,421,12148035741946829],
        11:[5,11,107,20149,430343,29398310846207096903147],
    }
    for f, factors in rows.items():
        exact_factor(h_boundary(f,2).numerator,factors)
    for p,fs in [(11,[7,19]),(13,[3,61]),(151,[3,7,1093]),(4091,[13,43,29947])]:
        exact_factor(p*p+p+1,fs)
        assert len(set(fs))==len(fs)
    assert all(v%4!=3 for f in (5,7) for v in rows[f])
    assert all(v%24!=19 for f in (5,7,11) for v in rows[f])
    for f, factors in [(5,[151,911]),(7,[701,70841])]:
        exact_factor(sum(19**j for j in range(f)),factors)
        assert len(set(factors))==len(factors)
    return rows


def maximal_power_intervals():
    checks=0
    for p in primerange(5,258):
        for a in range(1,17):
            lo,hi=(p-1)*p**a,p**(a+1)-1
            A=p**(a+2)-1
            B=sum(p**j for j in range(a+3))
            assert p*hi<A<(p+2)*lo
            assert (p+1)*hi<B<(p+3)*lo
            checks+=1
    return checks


def reciprocal_checks():
    checked=0
    for p in primerange(5,258):
        inv=[pow(i,-1,p) for i in range(1,p)]
        X=nmod_poly([0,1],p)
        for b in range(2,p):
            h=nmod_poly(inv[:b],p)
            r=nmod_poly(inv[:b][::-1],p)
            w=X*(h+r)
            assert w.derivative()==(b+1)*r
            if b==p-1:
                assert w.is_zero() and r==-h
            else:
                g=h.gcd(r)
                assert g==w.gcd(w.derivative())
                rad=g//g.gcd(g.derivative())
                assert (w%(X*rad*rad)).is_zero()
                assert 2*rad.degree()+1<=w.degree()<=b
            checked+=1
    # Actual sharp normalization from #644: primitive cubic pair, not q² top.
    n,p = 3**54,11
    Q=p
    while Q*p<=n:
        Q*=p
    b=n//Q
    assert strict(n) and b==5
    h=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
    D=h.gcd(nmod_poly(h.coeffs()[::-1],p))
    assert D==nmod_poly([1,1,1],p) and 2*D.degree()+1==b
    return checked


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("--sat",type=int,default=100000)
    cli.add_argument("--below",type=int,default=10000)
    a=cli.parse_args()
    print("boundary",boundary_checks(),flush=True)
    print("reciprocal identities",reciprocal_checks(),flush=True)
    print("maximal power intervals",maximal_power_intervals(),flush=True)
    print("saturated",saturated(a.sat),flush=True)
    print("below",below(a.below),flush=True)
