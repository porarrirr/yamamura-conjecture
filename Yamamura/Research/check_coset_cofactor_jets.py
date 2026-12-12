#!/usr/bin/env python3
"""Exact characteristic-p replay; python-flint 0.9.0 + SymPy 1.14.0."""
from hashlib import sha256
from math import factorial, gcd, lcm, prod
import argparse

from flint import fmpq, fmpz_poly, nmod_poly
from sympy import isprime, n_order, primerange


def X(p):
    return nmod_poly([0, 1], p)


def phi(d, p):
    return nmod_poly([int(x) % p for x in fmpz_poly.cyclotomic(d).coeffs()], p)


def inv(a, g):
    h, b, _ = a.xgcd(g)
    assert h == 1 and (a * b) % g == 1
    return b % g


def compressed(j, m, p):
    """Independent original #253 polynomial (uses all n denominators)."""
    assert 0 < j * m < p
    a = factorial(j - 1) % p
    cs = [(-1) ** (j - 1)]
    for h in range(m):
        b = 1
        for r in range(1, j + 1):
            b = b * (j * h + r) % p
        cs.append(a * pow(b, -1, p) % p)
    return nmod_poly(cs, p)


def cofactor2(j, m, g):
    """Canonical cofactor remainders modulo G and G^2 from two local jets."""
    p = g.modulus()
    assert g.degree() > 0 and 0 < j * m < p and j + 2 < p
    y = X(p)
    gp = g.derivative()
    xi = inv(y, g)
    yi = inv(y - 1, g)
    gi = inv(gp, g)
    c = m * pow(pow(j, j + 1, p) * (j + 1) % p, -1, p) % p
    v0 = (c * xi.pow_mod(j, g) * yi * gi.pow_mod(j + 1, g)) % g
    a = (m + 1 - (j + 1) ** 2 * pow(2, -1, p)) % p
    rate = (a * xi - 2 * yi) * pow(j + 2, -1, p)
    gterm = (j + 1) * pow(2, -1, p) % p
    vp = (v0 * (rate - gterm * gp.derivative() * gi)) % g
    w = ((vp - v0.derivative()) * gi) % g
    return v0, v0 + g * w


def choose_row(n, h, p):
    row = [1]
    for i in range(1, h):
        row.append(row[-1] * (n - i + 1) * pow(i, -1, p) % p)
    return row


def cofactor_series(j, m, g, depth):
    """Root-free reconstruction modulo G^depth by binomial-change jets."""
    p = g.modulus()
    assert 0 < depth and j + depth < p and 0 < j * m < p
    y = X(p)
    o = nmod_poly([1], p)
    z = nmod_poly([], p)
    assert g.degree() > 0 and y.pow_mod(m, g) == 1
    ji = choose_row(j, depth + 1, p)
    ni = choose_row(j * m, depth + 1, p)

    def mul(a, b, L):
        return [sum((a[k] * b[i - k] for k in range(i + 1)
                     if k < len(a) and i - k < len(b)), z) % g for i in range(L)]

    def div(a, b, L):
        bi = inv(b[0], g)
        out = []
        for i in range(L):
            v = a[i] - sum((b[k] * out[i - k] for k in range(1, i + 1)
                             if k < len(b)), z)
            out.append((v * bi) % g)
        return out

    def compose(f, L):
        # Horner with y*(1+u)^j, all in (Fp[Y]/G)[u]/u^L.
        ans = [z] * L
        a = [(y * v) % g for v in ji[:L]]
        for v in reversed(f.coeffs()):
            ans = mul(ans, a, L)
            ans[0] = (ans[0] + int(v)) % g
        return ans

    # The RHS series ( (1+u)^n−1 )/( y(1+u)^j−1 ), divided by u.
    rhs = div([o * v for v in ni[1:]], [y - 1] + [y * v for v in ji[1:]], depth)
    scale = pow(j * (j + 1) % p, -1, p)
    tjet = []
    for i in range(1, depth + 1):
        tjet.append((scale * y * rhs[i - 1]) % g)
        scale = scale * (i + 1) * pow(j + i + 1, -1, p) % p if i < depth else scale

    gj = compose(g, depth + 1)
    assert gj[0] == 0
    GdivU = gj[1:]
    power = j + 1
    acc = [o]
    while power:
        if power & 1:
            acc = mul(acc, GdivU, depth)
        GdivU = mul(GdivU, GdivU, depth)
        power //= 2
    vjet = div(tjet, acc, depth)

    a = z
    gpow = o
    gi = inv(gj[1], g)
    gipow = o
    for k in range(depth):
        curr = compose(a, k + 1)[k]
        digit = ((vjet[k] - curr) * gipow) % g
        a += gpow * digit
        gpow *= g
        gipow = (gipow * gi) % g
    assert compose(a, depth) == vjet
    return a


def apply_operator(T, j):
    """Direct Euler product, independent of series composition/integration."""
    p = T.modulus()
    for r in range(j):
        T = nmod_poly([int(a) * (j * i - r) % p for i, a in enumerate(T.coeffs())], p)
    return T


def controls():
    all_depths = 0
    prime_cases = [(1, 25, 751, 25), (3, 15, 61, 5), (5, 15, 151, 15),
                   (7, 21, 211, 21), (9, 15, 181, 15), (11, 13, 157, 13)]
    for j, m, p, c in prime_cases:
        assert m % c == 0 and isprime(p)
        for g in [phi(c, p)] + [g for g, e in phi(c, p).factor()[1][:3] if e == 1]:
            v0, v1 = cofactor2(j, m, g)
            assert v1 % g == v0 == cofactor_series(j, m, g, 1)
            assert v1 == cofactor_series(j, m, g, 2)
            for h in range(1, 7):
                v = cofactor_series(j, m, g, h)
                y = X(p)
                modulus = g ** (h + 1)
                rhs = factorial(j - 1) % p * nmod_poly([0] + [1]*m, p)
                assert (apply_operator(g ** (j + 1) * v, j) - rhs) % modulus == 0
                assert v.degree() < h * g.degree()
                assert (v % g == v0 and (h == 1 or v % (g*g) == v1))
                all_depths += 1

    # Actual support (not just a synthetic kernel) at n=25, p=751.
    j, m, p = 1, 25, 751
    T = compressed(j, m, p)
    S = nmod_poly([1]*m, p)
    G = T.gcd(S)
    assert G.degree() > 0
    V, rem = divmod(T, G ** (j + 1))
    assert rem == 0 and V.gcd(G) == 1
    for h in range(1, 7):
        assert cofactor_series(j, m, G, h) == V % G**h
        all_depths += 1

    # Ensure the cutoff is only necessary: passing a short degree bound cannot
    # be interpreted as support (J=1, n=9, p=19 has a nonsupport factor).
    G = phi(3, 19).factor()[1][0][0]
    assert compressed(1, 9, 19).gcd(G) == 1
    assert cofactor2(1, 9, G)[1].degree() <= 9 - 2 * G.degree()
    return all_depths


def pair_control(p, d1, d2, full_check):
    # n = 1335^2, strict Q3. Old shared capacity and the triangle
    # both permit the pair at common J=89, but individual full-defect
    # bounds already reject it: this only isolates the two-jet gain.
    s, j, m = 1335, 89, 20025
    n = s*s
    assert n == j*m and 6*2**20 <= 4*n < 7*2**20 and isprime(p) and p > n
    fs = [int(n_order(p, d)) for d in (d1, d2)]
    assert fs == [j*55, j*165]
    for d, B in zip((d1, d2), (55, 165)):
        rad = prod({q for q in (3, 5, 89) if d % q == 0})
        base = int(n_order(p, rad))
        full_defect = d // gcd(d, pow(p, base, d) - 1)
        assert full_defect % j == 0 and int(n_order(p, d//j)) == B
        assert full_defect * (full_defect + 1) * base > n
    k = sum(fs)//j
    delta = m - (j + 1) * k
    assert k == 220 and delta == 225
    assert sum(fs) <= 27751  # triangular Stepanov bound recorded in the note
    Ps = [phi(d//j, p) for d in (d1, d2)]
    gf = [[g for g, e in Q.factor()[1] if e == 1] for Q in Ps]
    assert all(g.degree() == f for fs0, f in zip(gf, (55, 165)) for g in fs0)
    assert all(prod(gr) == Q for gr, Q in zip(gf, Ps))
    h = sha256()
    degrees = {}
    for a in sorted(gf[0], key=lambda g: list(map(int,g.coeffs()))):
        for b in sorted(gf[1], key=lambda g: list(map(int,g.coeffs()))):
            G = a*b
            u, v = cofactor2(j, m, G)
            assert u.degree() < k <= delta < 2*k
            assert v.degree() > delta
            if not degrees:
                assert u == cofactor_series(j, m, G, 1)
                assert v == cofactor_series(j, m, G, 2)
            degrees[v.degree()] = degrees.get(v.degree(), 0) + 1
            h.update((str(list(map(int,v.coeffs())))+'\n').encode())
    if full_check:
        T = compressed(j, m, p)
        assert apply_operator(T, j) == factorial(j-1) % p * nmod_poly([0]+[1]*m, p)
        direct = [T.gcd(Q).degree() for Q in Ps]
        assert direct == [0, 0]
        print("independent full T gcd degrees:", direct)
    print(f"p={p} d=({d1},{d2}) orbit counts={list(map(len,gf))} "
          f"first-jet accepts all, second degrees={degrees}, sha256={h.hexdigest()}")


def strength_anchor(a, p, compare_full=True):
    k = a*a - 2
    j = 2*k + 1
    m, n = j*a*a, (j*a)**2
    assert isprime(p) and isprime(j) and p > n and n == j*m
    b2 = 2**(n.bit_length()-1)
    assert 6*b2 <= 4*n < 7*b2
    assert int(n_order(p, j)) == k and int(n_order(p, j*j)) == j*k
    delta = m - (j + 1)*k
    assert 3*k <= delta == 3*k + 2 < 4*k
    assert j*k <= {235: 2731, 2629: 68507}[j*a]  # triangle capacities
    Q = phi(j, p)
    factors = Q.factor()[1]
    assert len(factors) == 2 and all(e == 1 and g.degree() == k for g, e in factors)
    assert prod(g for g, _ in factors) == Q
    degrees = []
    for g, _ in factors:
        V = cofactor_series(j, m, g, 4)
        assert V.degree() > delta
        assert V % (g*g) == cofactor2(j, m, g)[1]
        degrees.append(V.degree())
    if compare_full:
        T = compressed(j, m, p)
        assert T.gcd(Q) == 1
    print(f"strict capacity control: n={n} j={j} p={p} "
          f"cofactor degrees={degrees} > {delta}, 3 jets vacuous")


def exact_short_rows(a, r_hi=2):
    """Independent row-norm gcd; no cofactor jets or prime scan."""
    j = 2*a*a-3
    m = j*a*a
    P = fmpz_poly.cyclotomic(j)
    h, bits = 0, []
    for r in range(1, r_hi+1):
        coeff = []
        for i in range(j):
            row = [fmpq(1, j*k+r) for k in range(i,m,j)]
            while len(row)>1:
                row = [row[t]+row[t+1] if t+1<len(row) else row[t]
                       for t in range(0,len(row),2)]
            coeff.append(row[0])
        D = lcm(*(int(v.denominator) for v in coeff))
        A = fmpz_poly([int(D*v) for v in coeff])
        assert all(fmpq(c,D) == v for c,v in zip(A.coeffs(),coeff))
        raw = int(P.resultant(A))
        val = abs(raw)
        assert val
        bits.append(val.bit_length())
        h = gcd(val,h)
        # Independently validate norm reduction where all denominators are units.
        for p in (6911701,6911719):
            if isprime(p) and gcd(D,p)==1:
                assert int(phi(j,p).resultant(nmod_poly([int(x)%p for x in A.coeffs()],p))) == (
                    raw%p)
    print(f"short rows n={(j*a)**2}: norm bits={bits}, gcd bits={h.bit_length()}")
    return h


def below_degree_controls(a):
    """Exact remaining tests for all nonsplit p <= n away from J."""
    j = 2*a*a-3
    n = (j*a)**2
    d = j*j
    checked = []
    for p in primerange(2,n//(j+1)+1):
        if p==j:
            continue
        f = int(n_order(p,j))
        if pow(p,f,d)==1:
            continue
        q = p
        while q*p<=n:
            q*=p
        b = n//q
        if j*f>b-1:
            continue
        H = nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
        y = X(p)
        full = H.gcd(y.pow_mod(d,H)-1)
        lower = H.gcd(y.pow_mod(j,H)-1)
        assert full==lower
        checked.append((p,f,b))
    print(f"all below-degree nonsplit n={n} checked={checked}")
    return checked


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--pair-control", action="store_true")
    args = parser.parse_args()
    print("independent Euler/actual quotient depth controls:", controls())
    strength_anchor(5, 55229)
    strength_anchor(11, 6911701)
    assert exact_short_rows(5) == 47**91
    below_degree_controls(5)
    below_degree_controls(11)
    if args.pair_control:
        pair_control(1782241, 198025, 1782225, True)


if __name__ == "__main__":
    main()
