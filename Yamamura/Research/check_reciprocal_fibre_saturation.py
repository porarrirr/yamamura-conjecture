#!/usr/bin/env python3
"""Exact checks for reciprocal compression; optional degree-3,455,881 replay."""

import argparse
import math
import resource
import sys
import time

import flint
from flint import nmod_poly
import sympy as sp


def inverses(n, p):
    assert n < p
    result = [1] * (n + 1)
    for j in range(2, n + 1):
        result[j] = -(p // j) * result[p % j] % p
    return result


def compression(t, q, p):
    inv = inverses(t * q, p)
    c0 = pow(-1, t - 1, p) * pow(math.factorial(t - 1), -1, p) % p
    coeffs = [c0] + [math.prod(inv[t*j-i] for i in range(t)) % p
                     for j in range(1, q+1)]
    return coeffs, inv


def derivative_at(coeffs, k, y, p):
    # Horner evaluation of the k-th derivative, falling factorial as integer.
    a = 0
    for j in range(len(coeffs)-1, k-1, -1):
        a = (a*y + coeffs[j]*math.prod(range(j-k+1, j+1))) % p
    return a


def global_operator_controls():
    rows = 0
    for t in (1, 3, 5, 7, 9, 15, 21):
        for q in (3, 5, 9, 15, 25, 47):
            p = int(sp.nextprime(t*q))
            I, inv = compression(t, q, p)
            # Every monomial of the full Euler operator has coefficient 1
            # except the kernel constant. Check independent decimated rows.
            assert [I[j]*math.prod(t*j-a for a in range(t)) % p
                    for j in range(q+1)] == [0] + [1]*q
            for a in range(t):
                got = [I[j]*math.prod(t*j-b for b in range(t) if a != b) % p
                       for j in range(q+1)]
                want = [1 if a==0 else 0] + [inv[t*j-a] for j in range(1,q+1)]
                assert got == want
                rows += 1
    return rows


def local_jet_controls():
    rows = 0
    for t in (1, 3, 5, 7, 9, 15, 21, 35):
        # These are synthetic Hermite controls, not claimed stationary F_n.
        q = 3*(t+4)
        p = int(sp.nextprime(t*q))
        while p % 3 != 1:
            p = int(sp.nextprime(p))
        y = pow(int(sp.primitive_root(p)), (p-1)//3, p)
        assert pow(y, q, p) == 1 and y not in (0,1)
        z = pow(y,-1,p)
        A = (q+1-2*t-(t-1)**2*pow(2,-1,p)) % p
        a = []
        for u in (y,z):
            jet = q*pow(pow(t,t,p)*pow(u,t,p)*(u-1),-1,p) % p
            ratio = (A*pow(u,-1,p)-2*pow(u-1,-1,p)) % p
            a.append((jet,jet*ratio%p))
        X = nmod_poly([0,1],p)
        I = nmod_poly([],p)
        m = t+1
        # Hermite construction from local series and a two-factor CRT.
        for u,v,(c,d) in ((y,z,a[0]),(z,y,a[1])):
            B = (X-v)**(m+2)
            bu = int(B(u))
            bp = int(B.derivative()(u))
            b0 = c*pow(math.factorial(m)*bu,-1,p) % p
            b1 = ((d*pow(math.factorial(m+1),-1,p)-bp*b0)*pow(bu,-1,p)) % p
            I += (X-u)**m * B * (b0+b1*(X-u))
        cs = [int(I[j]) for j in range(q+1)]
        assert I.degree() <= q
        prolong = cs+[0]
        inc = [(a+b)%p for a,b in zip(prolong,prolong[::-1])]
        for u,(c,d) in zip((y,z),a):
            assert [derivative_at(cs,k,u,p) for k in range(m+2)] == [0]*m+[c,d]
            assert all(derivative_at(inc,k,u,p)==0 for k in range(m+1))
            tail = derivative_at(inc,m+1,u,p)
            assert tail == -(t*q+1)*c*pow(u,-1,p)%p != 0
            rows += 1
    return rows


def true_positive_control():
    n,p,t = 21,41,1
    I,_ = compression(t,n,p)
    vals = I+[0]
    X = nmod_poly([0,1],p)
    D = X**2+11*X+1
    F = nmod_poly(I,p)
    R = nmod_poly([1]*n,p)
    P = nmod_poly([(a+b)%p for a,b in zip(vals,vals[::-1])],p)
    assert D.gcd(D.derivative()).degree() == 0
    assert D.degree() == 2 and len(D.factor()[1]) == 1
    assert R.gcd(F) == D
    assert F%(D**2) == 0 and F%(D**3) != 0
    assert P%(D**3) == 0 and P%(D**4) != 0
    # Independent derivative relation in the residue field.
    x_inv = -X-11
    assert (P.derivative().derivative().derivative()
            +(n+1)*x_inv*F.derivative().derivative()) % D == 0


def q3(n):
    k = n.bit_length()-1
    return 6*(1<<k) <= 4*n < 7*(1<<k)


def leading_resultant(n,p,b):
    h = nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    x = nmod_poly([0,1],p)
    one = nmod_poly([1],p)

    def power_sum(k):
        if k==0:
            return one, nmod_poly([],p)
        a,v = power_sum(k//2)
        a2,v2 = a*a%h, v*(1+a)%h
        return (a2*x%h,(v2+a2)%h) if k%2 else (a2,v2)

    r = power_sum(n)[1]
    return (int(h.resultant(r))
            *pow(pow(b,-1,p),n-1-r.degree(),p)%p), int(h(1))


def lower_band_controls():
    for s,p,want in ((117,503,229),(225,1871,1782),
                     (315,3581,2184),(333,4013,4008)):
        n = s*s
        assert q3(n) and n%27==0 and n%p!=0 and n//p==27 and p>28
        assert sp.isprime(p) and p**2>n
        assert sp.n_order(p,27)==6 and sp.n_order(p,9)==2
        assert pow(p,1,9)==8
        # Degree 2 in compressed variable: 8 <= 9, but 10 > 8.
        I,_ = compression(3,9,p)
        I[0] = 0
        inc = I+[0]
        pol = nmod_poly([(a+b)%p for a,b in zip(inc,inc[::-1])],p)
        assert pol.degree()<=9 and int(pol[0])==0
        # Stationarity at a primitive ninth-root base would force this
        # degree-two Frobenius packet into the fourth-derivative gcd.
        g = pol.gcd(nmod_poly([1,0,0,1,0,0,1],p))
        for _ in range(4):
            pol = pol.derivative()
            g = g.gcd(pol)
        assert g.degree()==0
        r,h1 = leading_resultant(n,p,27)
        H = nmod_poly([0]+[pow(i,-1,p) for i in range(1,28)],p)
        assert int(nmod_poly([1]*n,p).resultant(H))==r==want and h1!=0
        assert pow(r,(p-1)//2,p)==(1 if s==117 else p-1)
        if s != 117:
            # Replay exact residues across the first nontrivial Q3 return.
            for j in range(1,101):
                inflation = p**(2*j)
                if q3(n*inflation):
                    inflated_r, _ = leading_resultant(n*inflation,p,27)
                    assert inflated_r == (pow(r,inflation,p)*
                                          pow(h1,inflation-1,p)) % p
                    assert pow(inflated_r,(p-1)//2,p)==p-1
                    print(f"strict Q3 tower return: s={s}, p={p}, j={j}")
                    break
            else:
                raise AssertionError("expected a nontrivial Q3 return")
    for t,p in ((1,11),(3,19),(5,31),(7,43),(9,37)):
        b = p-1
        assert b%t==0
        I,_ = compression(t,b//t,p)
        I[0] = 0
        ext = I+[0]
        assert all((a-pow(-1,t,p)*b)%p==0
                   for a,b in zip(ext,ext[::-1]))


def paired_anchor():
    n,p,t,q = 1859**2,3469321,169,20449
    assert q3(n) and sp.isprime(p) and p>n and n==t*q
    D = int(sp.n_order(p,n))
    f = int(sp.n_order(p,q))
    assert (D,f) == (10140,60) and pow(p,f//2,q) != q-1
    assert pow(p,D//2,n) != n-1
    admissible = [j for j in sp.divisors(n)
                  if n//j>1 and j*int(sp.n_order(p,n//j))==D]
    assert admissible == [1,13,169]
    assert all((j+1)*2*D<=n for j in admissible)
    assert 3*2*D<=n+1 and (t+2)*2*f>q+1
    cs, _ = compression(t,q,p)
    I = nmod_poly(cs,p)
    inc = cs+[0]
    P = nmod_poly([(a+b)%p for a,b in zip(inc,inc[::-1])],p)
    U = nmod_poly([1]*q,p)
    # An independent compressed stationarity check, not needed for the bound.
    g = U.gcd(I)
    for _ in range(t):
        if g.degree()==0:
            break
        I = I.derivative()
        g = g.gcd(I)
    assert g.degree() == 0
    assert P.degree() == q+1
    # Verify p^4-normalized whole-product unit at the separate witness p=23.
    assert n//23**4==12 and math.gcd(n,23)==1
    r,_ = leading_resultant(n,23,12)
    assert r==17 and pow(r,11,23)==22
    return n,p


def prime_power_no_gain():
    cases = 0
    for l0 in sp.primerange(3,50):
        l = int(l0)
        for A in range(1,13):
            for e in range(1,2*A):
                v = 2*A-e
                for c in sp.divisors(l-1):
                    if c%2:
                        continue
                    # All u, not just a search cutoff: the putative interval
                    # has length <2 and only needs adjacent integer squares.
                    lo = ((l**e+1)*c+l**v-1)//l**v
                    hi = ((l**e+2)*c-2)//l**v
                    assert math.isqrt(lo-1)==math.isqrt(max(lo-1,hi))
                    cases += 1
    return cases


def above_degree_resultant(n,p):
    inv = inverses(n,p)
    F = nmod_poly(inv,p)
    del inv
    return int(nmod_poly([1]*n,p).resultant(F))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large-full-resultant", action="store_true")
    args = parser.parse_args()
    before = time.monotonic()
    controls = global_operator_controls()
    jets = local_jet_controls()
    true_positive_control()
    no_gain = prime_power_no_gain()
    lower_band_controls()
    n,p = paired_anchor()
    for n0,p0,r in ((6561,6569,4444),(28561,28711,10212)):
        assert q3(n0) and sp.isprime(p0) and p0>n0
        assert above_degree_resultant(n0,p0)==r
        assert pow(r,(p0-1)//2,p0)==p0-1
    if args.large_full_resultant:
        h23 = nmod_poly([0]+[pow(j,-1,23) for j in range(1,13)],23)
        assert int(nmod_poly([1]*n,23).resultant(h23)) == 17
        r = above_degree_resultant(n,p)
        assert r==378427 and pow(r,(p-1)//2,p)==1
        print(f"optional degree-{n} full resultant: {r} (square)")
    print(f"PASS: {controls} Euler rows, {jets} synthetic jets, an actual cubic,"
          f" {no_gain} prime-power intervals, paired and below-band Q3 full-unit controls")
    print(f"Python {sys.version.split()[0]}, python-flint {flint.__version__},"
          f" SymPy {sp.__version__}; {time.monotonic()-before:.2f}s,"
          f" {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB")


if __name__ == "__main__":
    main()
