#!/usr/bin/env python3
"""Exact stationary quotient angular signs using only Smith data, gcd and Jacobi."""
from itertools import product
from math import gcd, isqrt, lcm, prod
from random import Random

from sympy import (Matrix, Poly, ZZ, cyclotomic_poly, jacobi_symbol,
                   nextprime, primerange, primitive_root, symbols)
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp

X = symbols("X")


def strip_support(m, bad):
    """Maximal divisor of m coprime to bad; no factorization."""
    assert m > 0 and bad > 0
    while (common := gcd(m, bad)) > 1:
        m //= common
    return m


def angular(factors, mat, excluded=2):
    """Determinant character of a quotient, retaining primes outside excluded."""
    assert len(factors) == mat.rows == mat.cols
    assert mat == mat.applyfunc(int)
    previous, result = 1, 1
    for j, m in enumerate(factors):
        assert m > 0 and m % previous == 0
        relative = strip_support(m // previous, 2 * excluded)
        previous = m
        if relative > 1:
            tail = mat[j:, j:].applyfunc(lambda x: int(x) % relative)
            value = int(jacobi_symbol(int(tail.det()), relative))
            if value == 0:
                raise ValueError("the multiplier is not a unit on the retained support")
            result *= value
    return result


def matrix_of(poly, g):
    """Integral multiplication by poly in Z[X]/(g), for g monic."""
    f = Poly(poly, X, domain=ZZ).rem(g)
    cols = []
    for _ in range(g.degree()):
        cols.append([int(f.nth(i)) for i in range(g.degree())])
        f = (f * Poly(X, X)).rem(g)
    return Matrix(cols).T


def quotient(f, g, modulus=None):
    """Return positive invariant factors and left Smith transformer."""
    B = matrix_of(f, g)
    if modulus is not None:
        B = hermite_normal_form(B.row_join(modulus * Matrix.eye(B.rows)))
    else:
        B = hermite_normal_form(B)
    assert B.rows == B.cols and B.det() != 0
    D, P, Q = smith_normal_decomp(DomainMatrix.from_Matrix(B).convert_to(ZZ))
    D, P, Q = D.to_Matrix(), P.to_Matrix(), Q.to_Matrix()
    assert P * B * Q == D
    ds = [abs(int(D[j, j])) for j in range(D.rows)]
    assert prod(ds) == abs(int(B.det()))
    return ds, P, P.inv()


def unit_sign(data, g, u, excluded=2):
    ds, P, Pinv = data
    M = P * matrix_of(u, g) * Pinv
    assert all(int(M[i, j]) * ds[j] % ds[i] == 0
               for i in range(len(ds)) for j in range(len(ds)))
    return angular(ds, M, excluded)


def probe_profile(data, g, excluded=2):
    """Compress all probe polynomials to fixed characteristic-polynomial tails."""
    ds, P, Pinv = data
    T = P * matrix_of(X, g) * Pinv
    previous, out = 1, []
    for j, m in enumerate(ds):
        relative = strip_support(m // previous, 2 * excluded)
        previous = m
        if relative == 1:
            continue
        assert all(int(T[i, k]) % relative == 0 for i in range(j, len(ds)) for k in range(j))
        tail = T[j:, j:].applyfunc(lambda x: int(x) % relative)
        C = Poly.from_list([int(c) % relative for c in tail.charpoly().all_coeffs()], X, domain=ZZ)
        out.append((relative, C))
    return out


def probe_sign(profile, u):
    pol = Poly(u, X, domain=ZZ)
    result = prod(int(jacobi_symbol(int(C.resultant(pol.rem(C))), m)) for m, C in profile)
    if result == 0:
        raise ValueError("the probe is not a unit on the retained support")
    return result


def prime_parity_polynomial(profile, p):
    """Diagnostic only: if p is known, recover the odd-depth contact polynomial."""
    P = Poly(1, X, modulus=p)
    for m, C in profile:
        v = 0
        while m % p == 0:
            m //= p
            v ^= 1
        if v:
            G = Poly(C, X, modulus=p)
            P = (P * G).exquo(P.gcd(G)**2)
    return P


def permutation_sign(factors, mat):
    """Independent cycle count; small odd finite modules only."""
    space = set(product(*(range(a) for a in factors)))
    remaining = set(space)
    while remaining:
        x = start = next(iter(remaining))
        size = 0
        while x in remaining:
            remaining.remove(x)
            size += 1
            x = tuple(sum(int(mat[i, j]) * x[j] for j in range(len(x))) % a
                      for i, a in enumerate(factors))
        assert x == start
        if size % 2 == 0:
            yield -1


def finite_group_controls():
    rng = Random(3542)
    count = 0
    for orders in [(1, 3, 45), (3, 9, 45), (3, 15, 75), (5, 5, 25),
                   (1, 7, 147), (3, 21, 105), (3, 15, 225)]:
        for _ in range(18):
            M = Matrix.eye(3)
            for _ in range(8):
                i, j = rng.sample(range(3), 2)
                elementary = Matrix.eye(3)
                if rng.randrange(3):
                    elementary[i, j] = orders[i] // gcd(orders[i], orders[j]) * rng.randrange(-9, 10)
                else:
                    elementary[i, i] = rng.choice([u for u in range(1, orders[i] + 1)
                                                   if gcd(u, orders[i]) == 1])
                M = elementary * M
            for excluded in (2, 3, 5, 105):
                reduced = [strip_support(m, excluded) for m in orders]
                assert angular(orders, M, excluded) == prod(permutation_sign(reduced, M))
                count += 1
    # Invariant orders (3,3): swap has zero diagonal, but no nonunit tail.
    swap = Matrix([[0, 1], [1, 0]])
    assert angular([3, 3], swap) == -1
    assert angular([5, 5], swap) == 1
    print("finite-group brute permutation controls", count)


def band_power(n, p):
    a, P = 0, 1
    while P * p <= n:
        a, P = a + 1, P * p
    return a, P


def band_poly(n, d, p, k):
    """p^a F_n reduced in (Z/p^k)[X]/(X^d-1) using exact period counts."""
    assert gcd(d, p) == 1
    a, P = band_power(n, p)
    modulus = p**k
    coeff = [0] * d
    coeff[0] = P % modulus
    for j in range(min(a, k - 1) + 1):
        r_lim = n // (P // p**j)
        inv_mod = p**(k - j)
        cycle = d * inv_mod
        turns, tail = divmod(r_lim, cycle)
        step = pow(p, a - j, d)
        for r in range(1, min(inv_mod, r_lim + 1)):
            if r % p == 0:
                continue
            weight = p**j * pow(r, -1, inv_mod)
            if turns:
                # gcd(inv_mod * step,d)=1, so each exponent gets one per full turn.
                for x in range(d):
                    coeff[x] += turns * weight
            for i in range(r, tail + 1, inv_mod):
                coeff[i * step % d] += weight
    return Poly.from_list([c % modulus for c in reversed(coeff)], X, domain=ZZ)


def direct_poly(n, d, p, k):
    a, P = band_power(n, p)
    m = p**k
    vals = [0] * d
    vals[0] = P % m
    for i in range(1, n + 1):
        b, r = 0, i
        while r % p == 0:
            b += 1
            r //= p
        vals[i % d] = (vals[i % d] + p**(a-b) * pow(r, -1, m)) % m
    return Poly.from_list(vals[::-1], X, domain=ZZ)


def split_depths(f, d, p, k):
    mod = p**k
    answer = []
    for y in range(1, p):
        if pow(y, d, p) != 1 or any(pow(y, a, p) == 1 for a in range(1, d)):
            continue
        # Raise to p^{k-1}; Frobenius is the identity on F_p.
        t = pow(y, p**(k - 1), mod)
        assert t % p == y and pow(t, d, mod) == 1
        value = 0
        for c in f.all_coeffs():
            value = (value * t + int(c)) % mod
        assert value != 0, ("raise precision", d, p, y, k)
        length = 0
        while value % p == 0:
            length += 1
            value //= p
        if length:
            answer.append((y, length))
    return answer


def split_anchor(n, p, k, ds):
    all_signs = {}
    for d in ds:
        assert (p-1) % d == 0 and n % d == 0
        g = Poly(cyclotomic_poly(d, X), X, domain=ZZ)
        f = band_poly(n, d, p, k)
        data = quotient(f, g, p**k)
        depths = split_depths(f, d, p, k)
        assert max(data[0]) < p**k and prod(data[0]) == p**sum(e for _, e in depths)
        profile = probe_profile(data, g)
        parity = prime_parity_polynomial(profile, p)
        expected_parity = Poly(prod(X-y for y, e in depths if e % 2), X, modulus=p)
        assert parity == expected_parity
        signs = {}
        for b in range(1, d):
            if gcd(b, d) != 1:
                continue
            u = sum(X**i for i in range(b))
            got = unit_sign(data, g, u)
            expected = prod(int(jacobi_symbol(sum(pow(y, i, p) for i in range(b)), p))**e
                            for y, e in depths)
            assert got == expected == probe_sign(profile, u)
            assert unit_sign(data, g, u, p) == 1
            signs[b] = got
        nonresidue = next(a for a in range(1,p) if jacobi_symbol(a,p) == -1)
        assert unit_sign(data,g,nonresidue) == (-1)**sum(e for _,e in depths)
        print("actual degree", str(n) if n < 10**8 else "3^21030",
              "p", p, "d", d, "depths", depths, "negative twists",
              [b for b in signs if signs[b] == -1], flush=True)
        all_signs[d] = (depths, signs)
    return all_signs


def small_global():
    # Without p-primary factoring: splitting off p=31 uses only gcd of invariants.
    n = 25
    L = lcm(*range(1, n + 1))
    g = Poly(cyclotomic_poly(5, X), X, domain=ZZ)
    f = Poly(L + sum((L//i)*X**i for i in range(1, n + 1)), X, domain=ZZ)
    full = quotient(f, g)
    assert prod(full[0]) == abs(int(g.resultant(f)))
    signs = split_anchor(n, 31, 4, [5])[5][1]
    for b, local in signs.items():
        u = sum(X**i for i in range(b))
        assert unit_sign(full,g,u) == local * unit_sign(full,g,u,31)
    W = prod(full[0])
    cross = gcd(W, abs(int(Poly(cyclotomic_poly(25, X), X, domain=ZZ).resultant(f))))
    assert full[0][-2] == 31 and cross == 1
    banned = full[0][-2] * cross
    assert unit_sign(full, g, X + 1) == 1
    assert probe_sign(probe_profile(full, g, banned), X + 1) == -1
    private = strip_support(W, banned)
    assert isqrt(private)**2 != private
    print("nontrivial signature after exact private-support cut", full[0], cross,
          "private", private, "twist X+1", -1)


def other_residue_controls():
    n, p, d = 13689, 11, 3
    g = Poly(cyclotomic_poly(d, X), X, domain=ZZ)
    f = band_poly(n,d,p,4)
    fm = f.rem(g)
    assert all(int(c) % p == 0 for c in fm.all_coeffs())
    assert any(int(c) % (p*p) != 0 for c in fm.all_coeffs())
    assert Poly(g, X, modulus=p).is_irreducible
    data = quotient(f, g, p**4)
    assert prod(data[0]) == p**2
    prof = probe_profile(data,g)
    assert prime_parity_polynomial(prof,p) == Poly(g,X,modulus=p)
    # Norm_{F_121/F_11}(x+3) = 7, which is nonsquare over F_11.
    assert probe_sign(prof,2) == 1
    assert unit_sign(data,g,X+3) == probe_sign(prof,X+3) == jacobi_symbol(7,p) == -1
    print("actual irreducible even-residue contact", n,d,p, data[0])
    # A ramified synthetic control: A=1-X at d=9 has norm 3.
    g = Poly(cyclotomic_poly(9, X), X, domain=ZZ)
    data = quotient(1-X,g)
    assert prod(data[0]) == 3
    assert probe_sign(probe_profile(data,g),1+X) == -1
    print("ramified residue sign", 9,3,-1)


def pow_x(exp, modulus, p):
    u, v = Poly(1, X, modulus=p), Poly(X, X, modulus=p)
    while exp:
        if exp & 1:
            u = (u * v).rem(modulus)
        v = (v * v).rem(modulus)
        exp //= 2
    return u


def harmonic_band(n, p):
    _, P = band_power(n,p)
    b = n // P
    assert P > 1 and b < p
    return Poly(sum(pow(i, -1, p)*X**i for i in range(1,b+1)), X, modulus=p)


def full_stationary_regular(n, p, roots):
    """Whole normalized stationary norm after removing known split contacts."""
    H = harmonic_band(n,p)
    one = Poly(X-1, X, modulus=p)
    R = Poly(prod(X-r for r in roots), X, modulus=p)
    B = one * R
    assert gcd(n,p) == 1 and 1 not in roots
    W = (pow_x(n,H*B,p)-1).exquo(B).rem(H)
    D = H.gcd(pow_x(n,H,p)-1)
    assert D == (R*one if int(H.eval(1)) % p == 0 else R)
    assert H.gcd(W).degree() == 0
    # Sign + because W's actual uncapped degree n-1-len(roots)
    # is even in these two applications; C is H.monic().
    k = n-1-len(roots)
    assert k % 2 == 0
    return pow(int(H.LC()),k,p)*int(H.monic().resultant(W)) % p


def finite_fibre_controls():
    count=0
    # Test all lower nonidentity geometric x at once, independent of splitting.
    for s in range(3,32,2):
        for p in (int(nextprime(s*s+j)) for j in (0,50,100)):
            lower = Poly(sum(X**i for i in range(s)), X, modulus=p)
            for r in range(1,s):
                C = Poly(sum(pow(r+s*j,-1,p)*X**j for j in range(s)), X, modulus=p)
                lower = lower.gcd(C)
            assert lower.degree() == 0
            count += 1
    print("above-degree full-fibre gcd controls",count)


def cross_square_anchor(census=False):
    s=3579
    n=s*s
    M=1 << (n.bit_length()-1)
    assert 6*M < 4*n < 7*M and s%3 == 0 and s%9 != 0
    p=19
    root_and_units=[]
    profiles={}
    for d,x in ((3,7),(9,17)):
        g=Poly(cyclotomic_poly(d,X),X,domain=ZZ)
        f=band_poly(n,d,p,2)
        assert split_depths(f,d,p,2) == [(x,1)]
        t=pow(x,p,p*p)
        val=int(f.eval(t))%(p*p)
        assert val%p == 0 and val != 0
        root_and_units.append(val//p)
        profiles[d]=probe_profile(quotient(f,g,p*p),g)
    assert root_and_units == [4,18]
    assert full_stationary_regular(n,p,[7,17]) == 18
    unit=18*prod(root_and_units)%p
    assert unit == 4 and jacobi_symbol(unit,p) == 1
    assert pow(17,s,p) == 7
    t=8
    assert jacobi_symbol(t,p)==-1
    merged_value=(pow(t,s,p)-7)*pow(t-17,-1,p)%p
    assert merged_value == 3 and jacobi_symbol(merged_value,p) == -1
    assert prod(probe_sign(profiles[d],1+X) for d in (3,9)) == 1
    assert prod(probe_sign(profiles[d],1+X+X**2+X**3) for d in (3,9)) == -1
    assert full_stationary_regular(n,7,[]) == 6
    print("actual square site:", n, "p=19, d3/d9 depths 1,1, unit",unit,
          "merged degree",s-1, "probe X-8",-1,"separate p=7 nonsquare unit",6)

    p=937
    H=harmonic_band(n,p)
    assert H.gcd(pow_x(n,H,p)-1) == Poly(X-72,X,modulus=p)
    assert pow(72,9,p)==1 and pow(72,3,p)!=1
    f=band_poly(n,9,p,2)
    val=int(f.eval(pow(72,p,p*p)))%(p*p)
    assert val == 820*p
    print("same order-9 angular word at p=937; unique full contact, depth 1, unit",820)
    assert [jacobi_symbol(sum(pow(72,i,p) for i in range(b)),p)
            for b in (1,4,7)] == [1,-1,1]

    if census:
        found=[]
        count=0
        for r0 in primerange(7,10**6):
            r=int(r0)
            if r%9 != 1:
                continue
            count+=1
            F=band_poly(n,9,r,1)
            z=pow(int(primitive_root(r)),(r-1)//9,r)
            found.extend((r,y) for j in (1,2,4,5,7,8)
                         if int(F.eval(y:=pow(z,j,r))) % r == 0)
        assert count==13063 and sorted(found)==[(19,17),(937,72)]
        print("complete split d=9 census through 10^6",count,sorted(found))


def dual_jacobi_control():
    s,n=3,9
    L=lcm(*range(1,n+1))
    A=Poly(L+sum((L//i)*X**i for i in range(1,n+1)),X,domain=ZZ)
    R=Poly(sum(X**(s*j) for j in range(s)),X,domain=ZZ)
    B=(A.rem(R)*Poly(A.as_expr().subs(X,X**s),X,domain=ZZ).rem(R)).rem(R)
    q=quotient(B,R)
    prof=probe_profile(q,R)
    out=[]
    for t in range(12,97,12):
        M=int(R.eval(t))
        assert gcd(M,prod(q[0]))==1
        rhs=int(jacobi_symbol(int(A.eval(t))*int(A.eval(t**s)),M))
        lhs=probe_sign(prof,X-t)
        assert lhs==rhs
        out.append(rhs)
    assert out==[1,1,1,-1,1,-1,-1,1]
    print("dual harmonic Jacobi controls", len(out),out)


def main():
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--census",action="store_true")
    args=parser.parse_args()
    finite_group_controls()
    finite_fibre_controls()
    dual_jacobi_control()
    cross_square_anchor(args.census)
    count = 0
    for n in (9, 25, 49, 121):
        for d in (3, 5, 7, 9):
            for p in (3, 5, 7, 13):
                if gcd(p,d) != 1:
                    continue
                for k in range(1, 5):
                    assert band_poly(n,d,p,k) == direct_poly(n,d,p,k)
                    count += 1
    print("independent dense harmonic band controls", count)
    small_global()
    assert split_anchor(13225,11,3,[5])[5][0] == [(3,1),(9,2)]
    other_residue_controls()
    print("starting mixed packet anchors", flush=True)
    for p, targets in [(19, [3,9]), (109, [9,27])]:
        cross = split_anchor(3**21030,p,2,targets)
        assert all(sum(e for _,e in row[0]) % 2 == 1 for row in cross.values())


if __name__ == "__main__":
    main()
