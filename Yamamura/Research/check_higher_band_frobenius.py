"""Exact replay of the higher-band directed-edge criterion (SymPy 1.14)."""

from collections import Counter
from functools import cache
from itertools import permutations
from math import gcd, isqrt, lcm, prod
import sys

from sympy import Poly, Symbol, divisors, factorint, isprime, resultant

X, Y = Symbol("x"), Symbol("y")
# (band, scale, isolated prime, finite-field factor type -> witness prime).
BANDS = {
    4: (3, 3607, {(1, 2): 5, (3,): 13}),
    5: (12, 69712604862632213751707, {(4,): 7, (1, 3): 41}),
    6: (10, 965749, {(5,): 11, (2, 3): 19}),
    7: (60, 25283933914324838326801338815986286667298621183237072171113311339540106643470942501706872424343,
        {(6,): 83, (1, 5): 41, (1,1,1,1,2): 59}),
    8: (105, 43, {(7,): 11, (2, 5): 59}),
}
ALTERNATE_ISOLATORS = {(4, 10): 593, (5, 7): 19, (7, 9): 101}
# Lucas certificates, including the large prime in Band 5. Small leaves use trial division.
LUCAS = {
    3607: (5, {2: 1, 3: 1, 601: 1}),
    69712604862632213751707: (2, {2: 1, 34856302431316106875853: 1}),
    34856302431316106875853: (2, {2: 2, 17: 2, 539351: 1, 55905172612517: 1}),
    539351: (13, {2: 1, 5: 2, 7: 1, 23: 1, 67: 1}),
    55905172612517: (2, {2: 2, 751: 1, 18610243879: 1}),
    18610243879: (3, {2: 1, 3: 1, 67: 1, 1621: 1, 28559: 1}),
    1621: (2, {2: 2, 3: 4, 5: 1}),
    28559: (11, {2: 1, 109: 1, 131: 1}),
    965749: (2, {2: 2, 3: 1, 7: 1, 11497: 1}),
    11497: (7, {2: 3, 3: 1, 479: 1}),
    25283933914324838326801338815986286667298621183237072171113311339540106643470942501706872424343:
        (5, {2: 1, 19: 1, 679229094755047153193: 1,
             979590961420565167014956844540250452192004848912098243606771114662120513: 1}),
    679229094755047153193: (3, {2: 3, 19: 1, 9296874077: 1, 480657523: 1}),
    9296874077: (2, {2: 2, 7: 2, 179: 1, 193: 1, 1373: 1}),
    1373: (2, {2: 2, 7: 3}),
    480657523: (2, {2: 1, 3: 1, 571: 1, 140297: 1}),
    140297: (3, {2: 3, 13: 1, 19: 1, 71: 1}),
    979590961420565167014956844540250452192004848912098243606771114662120513:
        (10, {2: 6, 3: 1, 11: 1, 3259: 1, 2226100727: 1, 98200569228398023: 1,
              651040008618110666305478774924418679459: 1}),
    3259: (3, {2: 1, 3: 2, 181: 1}),
    2226100727: (5, {2: 1, 29: 1, 38381047: 1}),
    38381047: (3, {2: 1, 3: 1, 11: 1, 47: 1, 12373: 1}),
    12373: (2, {2: 2, 3: 1, 1031: 1}),
    1031: (14, {2: 1, 5: 1, 103: 1}),
    98200569228398023: (3, {2: 1, 3: 1, 691: 1, 23685617276507: 1}),
    23685617276507: (2, {2: 1, 37665211: 1, 314423: 1}),
    37665211: (2, {2: 1, 3: 1, 5: 1, 11: 1, 311: 1, 367: 1}),
    314423: (5, {2: 1, 157211: 1}),
    157211: (2, {2: 1, 5: 1, 79: 1, 199: 1}),
    651040008618110666305478774924418679459:
        (3, {2: 1, 3: 5, 23: 1, 58242978047782310458532722752229261: 1}),
    58242978047782310458532722752229261:
        (2, {2: 2, 3: 1, 5: 1, 83: 1, 293: 1, 733: 1, 54455610996133410302677423: 1}),
    54455610996133410302677423:
        (6, {2: 1, 3: 2, 101: 1, 293: 1, 1597: 1, 6737: 1, 27743: 1, 342496589: 1}),
    1597: (11, {2: 2, 3: 1, 7: 1, 19: 1}),
    6737: (3, {2: 4, 421: 1}),
    27743: (5, {2: 1, 11: 1, 13: 1, 97: 1}),
    342496589: (2, {2: 2, 7: 1, 23: 1, 531827: 1}),
    531827: (2, {2: 1, 59: 1, 4507: 1}),
    4507: (2, {2: 1, 3: 1, 751: 1}),
}


@cache
def prime_cert(p):
    if p < 1000:
        return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
    a, fac = LUCAS[p]
    return (prod(q**e for q, e in fac.items()) == p - 1
            and all(prime_cert(q) for q in fac)
            and pow(a, p - 1, p) == 1
            and all(gcd(pow(a, (p - 1) // q, p) - 1, p) == 1 for q in fac))


def ppoly(b, L):
    # P_b(y) = L^(b-1) K_b(y/L).
    coeffs = []
    for j in range(1, b + 1):
        a, r = divmod(b * L**(b - j), j)
        assert not r
        coeffs.append(a)
    return Poly.from_list(coeffs[::-1], X)


def power(a, k, modulus):
    out = Poly(1, X, modulus=modulus.get_modulus())
    while k:
        if k & 1:
            out = (out * a).rem(modulus)
        a = (a * a).rem(modulus)
        k //= 2
    return out


def factor_type(P, p):
    poly = P.set_modulus(p)
    scalar, fac = poly.factor_list()
    check = Poly(scalar, X, modulus=p)
    a = Poly(X, X, modulus=p)
    for f,e in fac:
        d = f.degree()
        assert e == 1 and not (power(a,p**d,f)-a).rem(f)
        assert all(f.gcd(power(a,p**(d//q),f)-a).degree()==0 for q in factorint(d))
        check *= f
    assert check == poly
    return tuple(sorted(f.degree() for f, _ in fac))


def check_isolation(b, r, L, q, types):
    P = ppoly(b, L)
    for typ, p in types.items():
        assert prime_cert(p) and factor_type(P, p) == typ
    assert prime_cert(q) and (L * P(0) * P(L) * P.discriminant()) % q != 0
    # First eliminate Y, then X; remove the diagonal exactly.
    E = L**max(0, r-b-1) * Y**(b+1) - L**max(0, b+1-r) * X**r
    inner = resultant(P.as_expr().subs(X, Y), E, Y)
    all_pairs = int(resultant(P.as_expr(), inner, X))
    diag = int(resultant(P.as_expr(), E.subs(Y,X), X))
    offdiag, rem = divmod(all_pairs, diag)
    assert not rem and diag % q and offdiag % q == 0 and offdiag % (q*q) != 0
    print(f"Band {b}, r={r}, q={q}: odd directed edge isolated. P={P.as_expr()}")
    return P


def insert(pivots, x):
    while x:
        j = x.bit_length() - 1
        if j not in pivots:
            pivots[j] = x
            return
        x ^= pivots[j]


def check_edge_space(d):
    # Undirected incidence parity with parallel directed edges.
    edges = {(i, j): k for k, (i, j) in enumerate(
        (i, j) for i in range(d) for j in range(d) if i != j)}
    def mask(p):
        return sum(1 << edges[i, j] for i, j in enumerate(p) if i != j)
    B = {}
    for p in permutations(range(d)):
        insert(B, mask(p))
    assert len(B) == (d - 1)**2
    C = {}
    for i in range(1, d):
        insert(C, (1 << edges[0, i]) | (1 << edges[i, 0]))
        for j in range(1, d):
            if i != j:
                insert(C, (1 << edges[0, i]) | (1 << edges[i, j]) | (1 << edges[j, 0]))
    assert len(C) == len(B)
    flips = 0
    depth = {}
    for p in permutations(range(d)):
        if mask(p) == 0:
            continue
        for i in range(d - 1):
            t = list(range(d))
            t[i], t[i+1] = t[i+1], t[i]
            cp = tuple(t[p[t[j]]] for j in range(d))
            delta = mask(p) ^ mask(cp)
            if delta:
                k = delta.bit_length() - 1
                assert ((mask(p) >> k) ^ (mask(cp) >> k)) & 1
                flips += 1
                break
        else:
            raise AssertionError("non-identity permutation centralizes all adjacent swaps")
        todo = set(range(d))
        lengths = []
        while todo:
            i = j = min(todo)
            length = 0
            while j in todo:
                todo.remove(j)
                j = p[j]
                length += 1
            lengths.append(length)
        typ = tuple(sorted(lengths))
        if typ in depth:
            continue
        V = {}
        fixed = tuple(range(d))
        for _ in range(1, lcm(*lengths)):
            fixed = tuple(p[j] for j in fixed)
            insert(V, mask(fixed))
        least = Poly(1,X,modulus=2)
        for ell in set(lengths):
            least = least.lcm(Poly(X**ell - 1, X, modulus=2))
        rank = len(V)
        assert rank == least.degree() - 1
        insert(V, (1 << len(edges))-1)   # rational product of every edge
        assert len(V) == rank + (len(lengths)>1)
        depth[typ] = rank
    return flips, len(depth)


def edge_character_value(n, b, L, p, e=1):
    P = ppoly(b, L).set_modulus(p)
    a = Poly(X, X, modulus=p)
    r = (b+1)*p**e - n
    assert 0 < r <= p**e and b < p
    # Use the actual unscaled alpha: at e>1 residue Frobenius is its e-th power.
    a = a.mul_ground(pow(L, -1, p))
    v = power(a, p**e, P)
    numerator = power(v, b+1, P) - power(a, r, P)
    denominator = power(a, r, P) * (a - Poly(1, X, modulus=p))
    num = int(P.resultant(numerator)) % p
    den = int(P.resultant(denominator.rem(P))) % p
    assert den
    return num * pow(den, -1, p) % p


def direct_unit(n, b, L, p):
    """Independent recurrence for the full S_n, without a Frobenius edge."""
    P = ppoly(b, L).set_modulus(p)
    a = Poly(X, X, modulus=p).mul_ground(pow(L, -1, p))
    one = Poly(1, X, modulus=p)
    # Invariant: (x^k, 1+...+x^(k-1)); concatenate block lengths.
    u, v = one, Poly(0, X, modulus=p)
    h, j = a, one
    while n:
        if n & 1:
            u, v = (u*h).rem(P), (v+u*j).rem(P)
        h, j = (h*h).rem(P), (j+h*j).rem(P)
        n //= 2
    return int(P.resultant(v)) % p


def exact_scalar(n, p, e):
    """Independently expand the actual q F_n and S_n over F_p."""
    q = p**e
    H = [0]*(n+1)
    for i in range(1, n+1):
        k, j = 0, i
        while j % p == 0:
            k, j = k+1, j//p
        H[n-i] = 0 if k < e else pow(j, -1, p)
        assert k <= e
    return int(Poly.from_list([1]*n, X, modulus=p).resultant(
        Poly.from_list(H, X, modulus=p))) % p


def q3(n):
    k = n.bit_length()-1
    return 6*2**k <= 4*n < 7*2**k


def euler(a, p):
    k = pow(a % p, (p-1)//2, p)
    assert k in (0, 1, p-1)
    return -1 if k == p-1 else k


def check_band_square_probes():
    totals, hits, residues = Counter(), {}, {}
    for s in range(3, 1400, 2):
        n = s*s
        if not q3(n):
            continue
        for b, (L, _, _) in BANDS.items():
            if (n+b) % (b+1):
                continue
            p = (n+b)//(b+1)
            if p <= b or not isprime(p):
                continue
            P = ppoly(b, L)
            if (L * P(0) * P(L) * P.discriminant()) % p == 0:
                continue
            value = edge_character_value(n,b,L,p)
            assert value == direct_unit(n,b,L,p)
            typ = factor_type(P,p)
            if typ == (1,)*(b-1):
                assert value == 1
            if b == 4 and typ == (1,2):
                root = next(f for f,e in P.set_modulus(p).factor_list()[1] if f.degree() == 1)
                c = -int(root.nth(0)) % p
                assert value == (-653*c*c+77*c+42346)*pow(72900,-1,p)%p
            if b == 4 and typ == (3,):
                # Trace and norm of the two oriented ratios.
                assert (2657205000*value*value - 2438140500*value + 584395319) % p == 0
            sign = euler(value,p)
            totals[b, sign] += 1
            if sign == -1:
                hits.setdefault((b,typ), (s,p,value))
            residues[s,b] = value
    assert residues[21,4] == 33 and residues[79,4] == 1154
    assert residues[319,4] == 6153
    # Same cubic transposition type and same rational edge-product character,
    # but opposite actual normalized signs in these two strict-Q3 cases.
    assert residues[329,4] == 16428
    for p in (1249,21649):
        assert p % 8 == 1 and factor_type(ppoly(4,3),p) == (1,2)
        assert euler(2*3607*162017,p) == 1
    assert euler(16428,21649) == 1
    assert all(euler(residues[s,4],p) == -1 for s,p in [(21,89),(79,1249),(319,20353)])
    assert exact_scalar(441,89,1) == pow(4,1-441,89)*33%89
    return dict(sorted(totals.items())), dict(sorted(hits.items()))


def check_diagonal_coverage_cut():
    # For 317^2 all admissible m=b+1 are divisors of n-1 and <=317.
    s = 317
    n = s*s
    ms = [m for m in divisors(n-1) if 3 <= m <= s]
    certificate = [(m, (n-1)//m+1, factorint((n-1)//m+1)) for m in ms]
    assert prod([2**3,3,53,79]) == n-1 and q3(n)
    assert all(prime_cert(q) for q in (2,3,53,79))
    assert len(ms) == 14
    assert all(len(f) >= 2 and prod(q**k for q,k in f.items()) == N
               and all(isprime(q) for q in f) for _,N,f in certificate)
    # Exhaustive integer candidate search for |delta| <= 4. m <= p^e implies
    # m(m-1) <= n-1+delta, and 317 is still a safe upper bound here.
    nearby = []
    for delta in range(-4, 5):
        for m in divisors(n-1+delta):
            if not 3 <= m <= 317:
                continue
            q = (n-1+delta)//m+1
            f = factorint(q)
            if len(f) != 1:
                continue
            p,e = next(iter(f.items()))
            b = m-1
            if p > b and p > 2 and 0 < b+delta <= q:
                nearby.append((b,delta,p,e))
    assert nearby == [(258,4,389,1)]
    L = lcm(*range(1,259))
    p = 389
    value = edge_character_value(n,258,L,p)
    assert value == direct_unit(n,258,L,p) == 363 and euler(value,p) == -1
    return certificate, nearby, value


def main():
    print(sys.version.split()[0])
    for b,(L,q,types) in BANDS.items():
        check_isolation(b,b,L,q,types)
        print("cyclic rank", (b-2)**2, "(commutator flips, depth types)",check_edge_space(b-1))
    for (b,r),q in ALTERNATE_ISOLATORS.items():
        L,_,types = BANDS[b]
        check_isolation(b,r,L,q,types)
    n,p,L = 115**2,2647,3
    assert q3(n) and n == 5*p-10 and edge_character_value(n,4,L,p) == direct_unit(n,4,L,p) == 2184
    assert euler(2184,p) == -1
    print("Band counts, first witness by splitting type:", check_band_square_probes())
    print("317² coverage cut and alternate-offset witnesses:", check_diagonal_coverage_cut())
    for s,expected,sign in [(21,3,1),(29,14,1),(57,18,-1)]:
        p,b,n = s+2,s-2,s*s
        L = lcm(*range(1,b+1))
        assert q3(n) and prime_cert(p) and n == (b+1)*p-b
        assert direct_unit(n,b,L,p) == edge_character_value(n,b,L,p) == expected
        assert euler(expected,p) == sign


if __name__ == "__main__":
    main()
