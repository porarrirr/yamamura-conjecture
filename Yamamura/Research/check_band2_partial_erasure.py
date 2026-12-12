"""Exact replay of coordinate-wise Band-2 erasure certificates."""
from itertools import combinations
from math import lcm
from flint import nmod_poly
from sympy import isprime, primerange
from sympy.ntheory.modular import crt


def residues(s, p):
    n = s * s
    x = pow(-2, s, p)
    y = pow(x, s, p)
    a = (1 - x) * pow(3, -1, p) % p * pow(2, 1 - s, p) % p
    b = (s if x == 1 else (1 - y) * pow(1 - x, -1, p)) * pow(2, s - n, p) % p
    return a, b


def bit(v, p):
    assert v % p
    return int(pow(v, (p - 1) // 2, p) == p - 1)


def observations(s, p):
    a, b = residues(s, p)
    return (bit(a, p) if a else None, bit(b, p) if b else None,
            bit(a*b, p) if a and b else None)


def excluded(equations, nuisance):
    """No squarefree product of nuisance primes fits the observed signs."""
    basis = {}
    for p, sign in equations:
        mask = sum((bit(q, p) << i) for i, q in enumerate(nuisance))
        while mask and mask.bit_length() in basis:
            another, rhs = basis[mask.bit_length()]
            mask ^= another
            sign ^= rhs
        if not mask and sign:
            return True
        if mask:
            basis[mask.bit_length()] = mask, sign
    return False


def rank_test(rows, nuisance, partial):
    return tuple(excluded(((p, obs[i]) for p, obs in rows
                          if obs[i] is not None and (partial or obs[2] is not None)),
                          nuisance) for i in range(3))


def band(s, p):
    n = s*s
    power = p
    while power*p <= n:
        power *= p
    return power if 2*power <= n < 3*power else None


def discover():
    nuisance = (3, 5, 7)
    primes = list(primerange(11, 90_000))
    seen = {}
    for s in range(5, 415, 2):
        n = s*s
        k = n.bit_length()-1
        if not 6*2**k <= 4*n < 7*2**k:
            continue
        rows = [(p, observations(s, p)) for p in primes if band(s, p)]
        singular = [(p, v) for p, v in rows if v[2] is None and (v[0] is not None or v[1] is not None)]
        reg = [(p, v) for p, v in rows if v[2] is not None][:18]
        for p0, v in singular:
            kind = "A" if v[0] is not None else "B"
            if kind in seen:
                continue
            for r in combinations(reg, 4):
                old = rank_test(r, nuisance, False)
                if old[2] and not all(old) and all(rank_test(r+((p0,v),),nuisance,True)):
                    seen[kind] = (s, tuple(p for p, _ in r)+(p0,))
                    break
        if len(seen) == 2:
            break
    print(seen)



def dense(s, p):
    """Actual integer-source resultants, independent of the Band-2 formula."""
    n = s*s
    power = band(s, p)
    assert power is not None
    L = lcm(*range(1, n+1))
    g = nmod_poly([L % p] + [(L//j) % p for j in range(1, n+1)], p)
    low = nmod_poly([1]*s, p)
    high = nmod_poly([int(j % s == 0) for j in range(n-s+1)], p)
    a, b = residues(s, p)
    u = L//power % p
    assert u
    ar, br = low.resultant(g), high.resultant(g)
    assert ar == a * pow(u, s-1, p) % p
    assert br == b * pow(u, n-s, p) % p
    return ar, br


def odd_positive_crt(ps, xs):
    r, m = crt([2, *ps], [1, *xs])
    return int(r or m)


def model_product(ps, rs, u):
    """Realize exact residues while the product has squareclass u."""
    def base_residue(p, a, b):
        target = bit(a, p) if a else (bit(b*u, p) if b else 0)
        return next(x for x in range(1, p) if bit(x, p) == target)
    r = odd_positive_crt(ps, [base_residue(p, a, b) for p, (a,b) in zip(ps, rs)])
    def sq_root(p, x, c):
        return next(z for z in range(p) if c*z*z % p == x)
    x = odd_positive_crt(ps, [sq_root(p, a, r) for p, (a,b) in zip(ps, rs)])
    y = odd_positive_crt(ps, [sq_root(p, b, u*r) for p, (a,b) in zip(ps, rs)])
    A, B = r*x*x, u*r*y*y
    assert all((A % p, B % p) == pair for p, pair in zip(ps, rs))
    assert A*B == u*(r*x*y)**2


def replay():
    panels = (
        (83, (2297, 2309, 2311, 2383, 2657), (True, False, True)),
        (165, (23, 101, 107, 9091, 10891), (False, True, True)),
    )
    for s, ps, old in panels:
        k = (s*s).bit_length()-1
        assert 6*2**k <= 4*s*s < 7*2**k
        assert all(isprime(p) for p in ps)
        rows = [(p, observations(s, p)) for p in ps]
        assert rank_test(rows, (3, 5, 7), False) == old
        assert rank_test(rows, (3, 5, 7), True) == (True, True, True)
        for p in ps:
            dense(s, p)
        print(f"s={s}, K={k}, old {old}, new (True, True, True)")
    assert residues(55, 11) == (0, 0) and dense(55, 11) == (0, 0)
    # Exhaust all pairs of residues at 3, 5 and 7 compatible with
    # product squareclass 1, 11 or 13. Preserve zero patterns too.
    from itertools import product
    ps = (3, 5, 7)
    total = 0
    for u in (1, 11, 13):
        options = [tuple((a,b) for a in range(p) for b in range(p)
                         if not a*b or bit(a*b, p) == bit(u, p)) for p in ps]
        for rs in product(*options):
            model_product(ps, rs, u)
            total += 1
    print(f"PASS: 11 dense source rows and {total} exact CRT models")


if __name__ == "__main__":
    replay()
