"""Independent norm and p-adic support checks for the joint content marks."""
from time import monotonic

from flint import nmod_poly
from sympy import jacobi_symbol, primerange, primitive_root


def q3(n):
    K = n.bit_length()-1
    return 6*(1 << K) <= 4*n < 7*(1 << K)


def power_band(n, p):
    pe = p
    while p*pe <= n:
        pe *= p
    return pe, n//pe


def norm_at_three(q, d, n):
    p = 3
    x = nmod_poly([0, 1], p)
    cyc = x**d-1
    phi = cyc//(x**(d//q)-1)
    # Sum only terms with nonnegative valuation after normalization:
    # terms with denominators divisible by pe are the only survivors.
    pe, b = power_band(n,p)
    coeff = [0]*d
    for j in range(1,b+1):
        coeff[pe*j % d] += pow(j,-1,p)
    a = nmod_poly([t % p for t in coeff],p)
    g = int(primitive_root(d))**2 % d

    def conjugate(f, k):
        coeff = [0]*d
        for i,c in enumerate(f.coeffs()):
            coeff[k*i % d] = int(c)
        return nmod_poly(coeff,p)

    # Quotient-ring product over all quadratic-residue classes, using
    # the cyclic finite group, independent of the cyclotomic-unit formula.
    steps = (d-d//q)//2
    out, used, count = nmod_poly([1],p), 0, 1
    while steps:
        if steps % 2:
            out = (out*conjugate(a,pow(g,used,d))) % cyc
            used += count
        steps //= 2
        if steps:
            a = (a*conjugate(a,pow(g,count,d))) % cyc
            count *= 2
    return out % phi


def all_below_content_support(q):
    n = q*q
    assert q3(n)
    roots, checked = [], 0
    for p0 in primerange(3,n+1):
        p = int(p0)
        if p == q:
            # Over q only the n-th coefficient of q² F_n survives;
            # its unit value at torsion makes the ramified push a unit.
            continue
        _, b = power_band(n,p)
        H = nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
        x = nmod_poly([0,1],p)
        D = (pow(x,n,H)-1).gcd(H)
        # Remove the identity explicitly before counting singular roots.
        if H(1) == 0:
            D //= x-1
        checked += 1
        if D.degree() > 0:
            assert D.degree() == 1 and p % q == 1
            a = (-int(D[0])*pow(int(D[1]),-1,p)) % p
            assert a != 1 and pow(a,q,p) == 1 and H(a) == 0
            roots.append((p,b,a))
    return checked, roots


def main():
    start = monotonic()
    pushes = 0
    for q,a in [(7,1),(7,2),(23,1),(47,1),(79,1),(167,1),(239,1),(263,1)]:
        n = q**(2*a)
        _,b = power_band(n,3)
        terms = [norm_at_three(q,q**j,n) for j in range(1,2*a+1)]
        # Each product must lie in the expected quadratic subfield with
        # the same orientation: identify ζ_q via ζ_(q^j)^(q^(j-1)).
        z = nmod_poly([0,1],3)
        for j,T in enumerate(terms,1):
            d = q**j
            phi = (z**d-1)//(z**(d//q)-1)
            lift = nmod_poly([0],3)
            for i,c in enumerate(terms[0].coeffs()):
                lift += int(c)*z**(i*(d//q))
            assert T == lift % phi
        phi1 = (z**q-1)//(z-1)
        assert pow(terms[0],2*a,phi1) == (1 if b == 1 else pow(-q,a,3))
        if q % 3 == 2:
            assert pow(terms[0],2*a,phi1) == 1
        pushes += len(terms)
    checked = 0
    expected = {7:[],79:[317],167:[],239:[479,5737]}
    for q, want in expected.items():
        count, roots = all_below_content_support(q)
        assert [p for p,_,_ in roots] == want
        checked += count
        print("actual lower/upper support",q,count,roots)
    # Exact arithmetic checks of the three character consequences and
    # the split/inert labels for singleton squarefree support.
    sign_rows = 0
    for q in (7,23,47,79,167,239):
        for g in range(1,24*q,2):
            if g % q == 0:
                continue
            neg = jacobi_symbol(g,q) == -1
            a = 3 if q % 3 == 2 else 7
            if ((-g if neg else g)-a) % 8:
                continue
            assert jacobi_symbol(q,g) == -1
            if q % 3 == 2 and (-g if neg else g) % 3 == 1:
                assert g % 24 == (5 if neg else 19)
                assert jacobi_symbol(2,g) == jacobi_symbol(3,g) == -1
            sign_rows += 1
    print(f"{pushes} relative pushes mod 3; {checked} below-degree primes; "
          f"{sign_rows} sign checks; {monotonic()-start:.3f}s")


if __name__ == "__main__":
    main()
