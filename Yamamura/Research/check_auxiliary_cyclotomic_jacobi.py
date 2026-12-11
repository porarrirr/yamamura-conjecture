"""Factorization-free Jacobi projection of auxiliary cyclotomic probes."""
from functools import cache
from math import gcd, lcm, prod
from time import monotonic

from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly
from sympy import Poly, QQ, factorint, invert, jacobi_symbol, primitive_root, symbols


@cache
def coeff(n):
    l = lcm(*range(1,n+1))
    return [l]+[l//j for j in range(1,n+1)]


def q3(n):
    m = 1 << (n.bit_length()-1)
    return 3*m <= 2*n and 4*n < 7*m


def exponents(q):
    d = q*q
    ph = d-q
    g = int(primitive_root(d))
    M = 1 << (d.bit_length()-1)
    a0 = (M+q)*pow(2,-1,d)%d
    xs = [a0]
    for ell in factorint(q-1):
        if ell == 2:
            continue
        shift = pow(g,ph//ell,d)
        assert shift!=1 and pow(shift,ell,d)==1
        xs += [x*shift%d for x in xs]
    # For primitive a, the rational scalar contributes zero mod 2.
    def dy(x):
        # c_{q^2}(u) is odd iff q|u but q^2 does not divide u.
        return sum(u%q==0 and u%d!=0 for u in (2*x+M,2*x-M))%2
    assert list(map(dy,xs)) == [1]+[0]*(len(xs)-1)
    assert [dy(-x) for x in xs] == [dy(x) for x in xs]
    return xs


def jacobi_pair(q,t):
    n=q*q
    assert q3(n) and t%4==2 and (t+1)%q
    b=(-t)**q
    modulus=(b**q-1)//(b-1)
    assert modulus==sum(b**j for j in range(q))
    context = fmpz_mod_poly_ctx(modulus)
    A = context(coeff(n))
    unit = pow(-t,-1,modulus)
    xs = exponents(q)
    rows=[]
    for a in xs + [-x%n for x in xs]:
        z=pow(unit,pow(a,-1,n),modulus)
        val=int(A(z))
        J=int(fmpz(val).jacobi(fmpz(modulus)))
        assert bool(J)==(gcd(val,modulus)==1)
        if q<=7:
            # Independent literal Horner remainder and SymPy Jacobi.
            acc=0
            for v in reversed(coeff(n)):
                acc=(acc*z+v)%modulus
            assert acc==val and int(jacobi_symbol(acc,modulus))==J
        rows.append(J)
    return tuple(rows[:len(xs)]),tuple(rows[len(xs):]),modulus


def exact_screens(q):
    n=q*q
    A=fmpz_poly(coeff(n))
    ph=[int(j%q==0) for j in range(n-q+1)]
    upper=int(fmpz_poly(ph).resultant(A))
    lower=int(fmpz_poly([1]*q).resultant(A))
    x=symbols("x")
    Q=Poly.from_list(ph[::-1],x,domain=QQ)
    P=Poly.from_list(coeff(n)[::-1],x,domain=QQ)
    bezout=invert(P,Q).mul_ground(upper)
    assert all(v.q==1 for v in bezout.all_coeffs())
    B=fmpz_poly([int(v) for v in reversed(bezout.all_coeffs())])
    assert (B*A)%fmpz_poly(ph)==upper
    C=gcd(*[int(v) for v in B])
    assert C==1 and lower%2==1 and upper%2==1
    return lower,C,upper


def screened_rows():
    for q,r,F,left,right in [
        (5,1,(),(-1,),(1,)),
        (7,5,(),(-1,1),(1,1)),
        (5,5,(4572551,19970551,343274051),(-1,),(1,)),
    ]:
        U,C,V=exact_screens(q)
        for p in F:
            assert V%p==0 and V%(p*p)!=0 and U%p!=0
        t=2*abs(U)*C*prod(F)*r
        assert t%(abs(U)*C*prod(F))==0
        first,second,N=jacobi_pair(q,t)
        assert (first,second)==(left,right) and prod(first+second)==-1
        print("screened full rational odd witness",q,"excluded primes",F,
              "collision index content",C,"modulus bits",N.bit_length(),flush=True)


def main():
    start=monotonic()
    expected = [
        # q,t,J(+a),J(-a)
        (5,2,(1,),(1,)),
        (5,6,(1,),(-1,)),
        (7,2,(-1,1),(1,-1)),
        (7,10,(1,1),(-1,1)),
        (29,2,(-1,-1),(-1,1)),
        (41,6,(1,1),(-1,1)),
        (59,2,(-1,1),(-1,-1)),
        (59,6,(1,1),(-1,1)),
        (83,6,(-1,-1),(-1,1)),
        (113,2,(1,-1),(1,1)),
    ]
    for q,t,left,right in expected:
        first,second,m=jacobi_pair(q,t)
        assert (first,second)==(left,right)
        print(q,t,first,second,m.bit_length(),
              "2-power order" if prod(first)==1 else "unresolved by direct row",
              "split" if prod(first+second)==-1 else "unresolved by inverse row",
              flush=True)
    screened_rows()
    print(f"{len(expected)} unscreened and three screened rows, factorization unused, "
          f"{monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
