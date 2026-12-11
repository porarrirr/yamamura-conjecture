"""Replay actual imaginary quadratic pushes mod 8, and below-degree support."""
from math import prod
from time import monotonic

from flint import nmod_poly
from sympy import divisors, factorint, isprime, mobius, primitive_root, primerange


def q3(n):
    scale = 1 << (n.bit_length()-1)
    return 6*scale <= 4*n < 7*scale


def norm_mod8(q, d, n):
    z = nmod_poly([0, 1], 8)
    cyc = z**d - 1
    num, den = nmod_poly([1],8), nmod_poly([1],8)
    for e0 in divisors(d):
        e = int(e0)
        mu = mobius(d//e)
        if mu == 1:
            num *= z**e - 1
        elif mu == -1:
            den *= z**e - 1
    phi, residue = divmod(num, den)
    assert not residue

    def conj(f, k):
        c = [0]*d
        for i, a in enumerate(f.coeffs()):
            c[(k*i) % d] = int(a)
        return nmod_poly(c, 8)

    s = 1 << (n.bit_length()-1)
    step = s//4
    # Exact reduction of 2^K F_n. Substitution z -> z^step permutes H
    # or swaps its coset, so include it in the literal computation.
    coeffs = [0]*d
    for t in range(1, n//step+1):
        v = (t & -t)
        coeffs[(t*step) % d] += (4//v)*pow(t//v, -1, 8)
    seed = nmod_poly([c % 8 for c in coeffs], 8)
    current = seed
    for p0, e in factorint(d).items():
        p = int(p0)
        dd = p**e
        ord0 = (p-1)*p**(e-1)
        local_g = int(primitive_root(dd))
        if p == q:
            local_g = local_g**2 % dd
            ord0 //= 2
        m = d//dd
        g = 1 + ((local_g-1)*pow(m,-1,dd) % dd)*m
        result, block, span = nmod_poly([1], 8), current, 1
        length, used = ord0, 0
        while length:
            if length % 2:
                result = (result*conj(block, pow(g, used, d))) % cyc
                used += span
            length //= 2
            if length:
                block = (block*conj(block, pow(g, span, d))) % cyc
                span *= 2
        current = result
    return current % phi


def marked_support(q, n):
    failures, checked = [], 0
    for p0 in primerange(3, n+1):
        p = int(p0)
        if p % 8 not in (3, 5) or p == q:
            continue
        pp = p
        while pp*p <= n:
            pp *= p
        b = n//pp
        H = nmod_poly([0]+[pow(i, -1, p) for i in range(1,b+1)], p)
        z = nmod_poly([0,1], p)
        g = (pow(z, n, H) - 1).gcd(H)
        # Only the nonidentity torsion occurs in the discriminant product.
        degree = g.degree() - int(H(1) == 0)
        if degree > 0:
            failures.append((p,b,degree))
        checked += 1
    return checked, failures


def main():
    start = monotonic()
    rows = [(7, 2), (23, 2), (47, 2), (71, 2), (79, 2), (167, 2),
            (239, 2), (263, 2), (7, 4)]
    pushes = 0
    for q, a in rows:
        assert isprime(q) and q % 8 == 7
        # When the degree is outside Q3, use an auxiliary n with the same
        # six dyadic leading slots. Those rows are not actual q^a claims.
        n = q**a
        deg = n
        if not q3(n):
            n = 6 * (1 << (n.bit_length()-3))
        for j in range(1, a+1):
            expected = (3 if q % 3 == 1 else 7) if j == 1 else 5
            T = norm_mod8(q, q**j, n)
            assert T == nmod_poly([expected],8), (q,j,T)
            pushes += 1
        print("pushes", q, a, "actual" if n == deg else "six-slot control")
    for s, q, expected in ((21,7,5),(115,23,1),(161,23,1),(231,7,1)):
        n = s*s
        assert q3(n)
        words = [norm_mod8(q, int(d), n) for d in divisors(n) if d % q == 0]
        # A relative element need not be a scalar at mixed conductors.
        # Each factor belongs to the same quadratic subfield, read its
        # two values independently using the Gaussian-period trace.
        vals = []
        raw = [int(d) for d in divisors(n) if d % q == 0]
        Hq = {u*u % q for u in range(1,q)}
        for T,d in zip(words,raw):
            z = nmod_poly([0,1],8)
            den, num = nmod_poly([1],8), nmod_poly([1],8)
            for e0 in divisors(d):
                e = int(e0)
                if mobius(d//e) == 1: num *= z**e - 1
                if mobius(d//e) == -1: den *= z**e - 1
            phi = num//den
            Q = nmod_poly([0],8)
            for u in Hq:
                Q += z**(u*(d//q))
            Q %= phi
            coeff = [(a,b) for a in range(8) for b in range(8) if T == a+b*Q]
            assert len(coeff) == 1
            a,b = coeff[0]
            omega = [v for v in range(8) if (v*v+v+(q+1)//4) % 8 == 0]
            assert len(omega) == 2
            vals.append(tuple((a+b*v) % 8 for v in omega))
        assert tuple(prod(x[j] for x in vals)%8 for j in (0,1)) == (expected,expected)
        # The orientation switch between m=3 and m=9 cannot be omitted.
        if (s,q) == (21,7):
            assert vals[raw.index(21)][0] != vals[raw.index(21)][1]
            assert tuple(vals[raw.index(21)][j]*vals[raw.index(63)][j]%8
                         for j in (0,1)) == (3,3)
        pushes += len(words)
        print("mixed", s, q, len(words))
    for q in (167,239):
        assert q3(q*q)
        checked, failures = marked_support(q,q*q)
        assert not failures
        print("marked support", q, checked, "all units")
    print(f"{pushes} exact relative products; {monotonic()-start:.3f}s")


if __name__ == "__main__":
    main()
