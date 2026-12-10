#!/usr/bin/env python3
"""Sublinear-in-n order-189 modular norm test when n=s² and 189|s."""

from argparse import ArgumentParser
from math import gcd, isqrt, prod
from time import monotonic

from flint import fmpz_mod_poly_ctx, nmod_poly
from sympy import cyclotomic_poly, symbols

X = symbols("x")
PHI_189 = [int(a) for a in reversed(cyclotomic_poly(189, X, polys=True).all_coeffs())]
PHI_63 = [int(a) for a in reversed(cyclotomic_poly(63, X, polys=True).all_coeffs())]


def poly_product(items):
    while len(items) > 1:
        items = ([items[i] * items[i+1] for i in range(0, len(items)-1, 2)]
                 + items[(len(items)//2)*2:])
    return items[0]


def weighted_sums(H, points, width, offset, leading, ring):
    """One summation of H'/H at each point, by index modulo width."""
    z = H.multipoint_evaluate(points)
    dz = H.derivative().multipoint_evaluate(points)
    one = ring([1])[0]
    prefix = [one]
    for v in z:
        prefix.append(prefix[-1] * v)
    t = prefix[-1].inverse()
    out = [one * 0 for _ in range(width)]
    if leading:
        out[0] = one
    for i in range(len(points)-1, -1, -1):
        r = (i+offset) % width
        out[r] += dz[i] * prefix[i] * t
        t *= z[i]
    return out


def fold(n, d, ring):
    """Square n, d and s comparable by divisibility, CRT primes > n."""
    s = isqrt(n)
    assert s*s == n and n > 0 and d > 0 and n % d == 0
    assert s % d == 0 or d % s == 0
    B = s if s % d == 0 else n//d
    T = ring.gen()
    H = poly_product([T+d*j for j in range(B)])
    points = [d*B*k+r for k in range(n//(d*B)) for r in range(1, d+1)]
    assert len(points) == n//B and points[-1] + d*(B-1) == n
    return weighted_sums(H, points, d, 1, True, ring)


def fast_geometric_census(n, p, max_base=2000000):
    """Full geometric census: even cubic-base masks use F_p polynomial gcds."""
    from sympy import divisors, factorint, isprime
    assert n>1 and p>n and p%3==1 and p%7 in (1,2,4) and isprime(p)
    assert set(factorint(n)) <= {3,7}
    k = 1 if p%7==1 else 3
    L = gcd(n,p**k-1)
    assert L <= max_base
    ring = fmpz_mod_poly_ctx(p)
    T = ring.gen()
    base = nmod_poly([1]*L,p)
    total = 0
    rows = 0
    masks = []
    for f in divisors(n//L):
        mask = base
        for q in (3,7):
            if f%q == 0:
                nonfull = nmod_poly([p-1]+[0]*(L//q-1)+[1],p)
                mask = mask // mask.gcd(nonfull)
        if mask.degree() <= 0:
            continue
        per = n//f
        B = int(min(divisors(per//L), key=lambda x: x + per//x))
        d = f*L
        H = poly_product([T+d*j for j in range(B)])
        for r in range(f):
            if mask.degree() <= 0:
                break
            rows += 1
            points = [d*B*k+f*j+(r or f)
                      for k in range(per//(L*B)) for j in range(L)]
            poly = nmod_poly([int(v) for v in weighted_sums(
                H, points, L, 0 if r else 1, not r, ring)],p)
            mask = mask.gcd(poly)
        if mask.degree() > 0:
            total += f*mask.degree()
            masks.append((f,[int(v) for v in mask.coeffs()]))
    return total, rows, masks


def norm189(A, ring):
    """Division-free except reductions by monic polynomials."""
    a189, a63 = ring(PHI_189), ring(PHI_63)
    B = ring([int(v) for v in A]) % a189
    c = [int(u) for u in B.coeffs()]
    W = ring.gen()
    a, b, z = (ring(c[i::3]) % a63 for i in range(3))

    def mul(u, v):
        return (u*v) % a63

    def cube(u):
        return mul(mul(u, u), u)

    Q = (cube(a) + mul(W, cube(b)) + mul(W*W, cube(z))
         - 3*mul(W, mul(a, mul(b, z)))) % a63

    def sigma(u, k):
        coeffs = [0]*63
        for j, v in enumerate(u.coeffs()):
            coeffs[(j*k) % 63] += int(v)
        return ring(coeffs) % a63

    # Independent CRT axes: 29 mod (9,7) is (2,1);
    # 10 mod (9,7) is (1,3). Each has exact order six.
    for k in (29, 10):
        triple = mul(mul(Q, sigma(Q, k)), sigma(Q, k*k % 63))
        Q = mul(triple, sigma(triple, pow(k, 3, 63)))
    assert Q.degree() <= 0
    return int(Q[0])


def packed_test(n, ps):
    assert ps and len(set(ps)) == len(ps) and min(ps) > n
    m = prod(ps)
    ring = fmpz_mod_poly_ctx(m)
    a = fold(n, 189, ring)
    result = norm189(a, ring)
    g = gcd(result, m)
    return [p for p in ps if g % p == 0]


def root_digit(n, p, z, d=None):
    """Independent sublinear p² station value for roots in the s-subgroup."""
    s = isqrt(n)
    d = s if d is None else d
    assert s*s == n and p > n and 1 < z < p and pow(z, d, p) == 1
    m = p*p
    # z^p == z mod p and (z^d)^p == 1 mod p².
    lifted = pow(z, p, m)
    assert lifted % p == z and pow(lifted, d, m) == 1
    ring = fmpz_mod_poly_ctx(m)
    A = ring([int(u) for u in fold(n, d, ring)])
    v = int(A(lifted))
    assert v % p == 0, (n, p, z, "root is not stationary")
    return v//p


def controls():
    # Independent harmonic sums, plus a direct resultant per prime.
    for s, d, ps in [
        (21, 21, (443, 449)), (21, 63, (443, 449)), (63, 63, (3989, 4001)),
        (189, 189, (35729, 35731, 35747)),
        (378, 189, (142897, 142907)),
    ]:
        from sympy import isprime
        assert all(isprime(p) for p in ps)
        n = s*s
        ring = fmpz_mod_poly_ctx(prod(ps))
        packed = fold(n, d, ring)
        for p in ps:
            a = [0]*d
            a[0] = 1
            for j in range(1, n+1):
                a[j % d] = (a[j % d]+pow(j, -1, p)) % p
            assert [int(v) % p for v in packed] == a
            if d == 189:
                rr = nmod_poly(PHI_189, p).resultant(nmod_poly(a, p))
                assert norm189(packed, ring) % p == int(rr)

    n = 1750329
    ps = (103418533, 103418911, 438521581)
    from sympy import nextprime
    ps = (ps[0], int(nextprime(ps[1])), ps[2])
    assert packed_test(n, ps) == [103418533, 438521581]
    assert root_digit(n, 103418533, 101661808) == 7641937
    assert root_digit(n, 438521581, 244925164) == 45119055
    from sympy import primerange
    checked = 0
    for n0 in (21,49,63,147,441):
        ps0 = [int(p) for p in primerange(n0+1, 1000)
               if p%3==1 and p%7 in (1,2,4)]
        for p in ps0[:12]:
            f0 = nmod_poly([1]+[pow(j,-1,p) for j in range(1,n0+1)],p)
            assert fast_geometric_census(n0,p)[0] == nmod_poly([1]*n0,p).gcd(f0).degree()
            checked += 1
    assert checked == 60
    for p, z in [(103418533,101661808),(438521581,244925164)]:
        total, _, masks = fast_geometric_census(n,p)
        assert total == 1 and masks == [(1,[p-z,1])]
    print("PASS CRT/direct coefficients and resultants; 60 independent full GCD masks and both #518 masks/digits")


def split_mask(n, d, p):
    """Detect actual stationary roots restricted to mu_d over F_p."""
    assert p > n and (p-1) % d == 0
    ring = fmpz_mod_poly_ctx(p)
    a = nmod_poly([int(v) for v in fold(n, d, ring)], p)
    # G_d=1+X+...+X^(d-1) excludes the forbidden root 1.
    return nmod_poly([1]*d, p).gcd(a)


def split_scan(n, d, lo, hi, verifier):
    from subprocess import check_output
    from sympy import isprime
    assert isqrt(n) ** 2 == n and d > 1 and n % d == 0 and lo > n
    assert isqrt(n) % d == 0 or d % isqrt(n) == 0
    assert hi <= 10**12 and lo <= hi
    start = monotonic()
    seen = 0
    hits = []
    for p in range(lo+(1-lo) % d, hi+1, d):
        if not isprime(p):
            continue
        seen += 1
        mask = split_mask(n, d, p)
        if mask.degree() <= 0:
            continue
        hits.append((p, mask.degree()))
        print("split hit", n, d, p, "stationary in subgroup", mask.degree(), flush=True)
        if verifier:
            status = check_output([verifier, str(n), str(p)], text=True)
            print(status.strip(), flush=True)
    print("split scan", n, d, lo, hi, "eligible", seen, "hits", hits,
          "seconds", round(monotonic()-start, 3))


def witness_26040609():
    """Exact replay of the new above-degree witness, independent of C++."""
    n, p, z, order = 26040609, 62797519, 32052675, 35721
    assert n == 5103**2 and 6*2**24 <= 4*n < 7*2**24
    assert p > n and all(p%i for i in range(2,isqrt(p)+1))
    assert pow(z,order,p) == 1
    assert all(pow(z,order//q,p) != 1 for q in (3,7))
    assert gcd(n,p-1) == 107163
    total, rows, masks = fast_geometric_census(n,p)
    digit = root_digit(n,p,z,order)
    assert (total, rows, masks, digit) == (1,6,[(1,[p-z,1])],39281944)
    print(n,p,z,order,"stationary",total,"depth1Digit",digit,"oddDiscriminantValuation=1")


def band_two_transfer():
    """Band-two witness at n=9*26040609 using an old #518 prime."""
    n, p = 234365481, 103418533
    assert n == 15309**2 and 6*2**27 <= 4*n < 7*2**27
    assert 2*p <= n < 3*p and n < p*p
    assert all(p%i for i in range(2,isqrt(p)+1))
    a = pow(-2,n,p)
    g = (a-1)*pow(-3,-1,p) % p
    assert (a,g) == (85193674,75020642)
    assert pow(g,(p-1)//2,p) == p-1
    print(n,p,"band",2,"residue",g,"nonsquareUnit=1")


def scan(n, lo, hi, batch):
    from sympy import isprime
    assert hi <= 10**12 and lo > n and lo <= hi and batch > 0
    # This is discovery only for the completely split cohort at conductor 189.
    # The all-conductor C++ verifier separately accepts the cubic base cases.
    hits = []
    seen = 0
    ps = []
    start = monotonic()
    for p in range(lo + (1-lo) % 189, hi+1, 189):
        if not isprime(p):
            continue
        ps.append(p)
        if len(ps) == batch:
            z = packed_test(n, ps)
            hits.extend(z)
            seen += len(ps)
            if z:
                print("hits", z, flush=True)
            ps.clear()
    if ps:
        hits.extend(packed_test(n, ps))
        seen += len(ps)
    print("scan", n, lo, hi, "eligible", seen, "hits", hits,
          "seconds", round(monotonic()-start, 3))


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--primes', type=int, nargs='+')
    cli.add_argument('--n', type=int)
    cli.add_argument('--scan', type=int, nargs=2, metavar=('LOW', 'HIGH'))
    cli.add_argument('--batch', type=int, default=16)
    cli.add_argument('--split-scan', type=int, nargs=3, metavar=('D', 'LOW', 'HIGH'))
    cli.add_argument('--verifier')
    cli.add_argument('--root', type=int, nargs=2, metavar=('P', 'Z'))
    cli.add_argument('--root-divisor', type=int)
    cli.add_argument('--census', type=int, metavar='P')
    cli.add_argument('--witness-26040609', action='store_true')
    cli.add_argument('--band-two-transfer', action='store_true')
    args = cli.parse_args()
    if args.band_two_transfer:
        band_two_transfer()
    elif args.witness_26040609:
        witness_26040609()
    elif args.census:
        start = monotonic()
        print(args.n, args.census, 'full geometric', fast_geometric_census(args.n,args.census),
              'seconds', round(monotonic()-start, 3))
    elif args.root:
        from sympy import isprime
        assert args.n and isprime(args.root[0])
        print(args.n, *args.root, "depth1Digit", root_digit(args.n, *args.root, d=args.root_divisor))
    elif args.split_scan:
        split_scan(args.n, *args.split_scan, args.verifier)
    elif args.scan:
        scan(args.n, *args.scan, args.batch)
    elif args.primes:
        from sympy import isprime
        assert args.n and all(isprime(p) for p in args.primes)
        start = monotonic()
        print(args.n, "hits", packed_test(args.n, args.primes),
              "seconds", round(monotonic()-start, 3))
    else:
        controls()
