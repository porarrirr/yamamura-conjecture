#!/usr/bin/env python3
"""All-prime parity protection at 231^2, using only the 11-free conductors."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from math import lcm, prod
from pathlib import Path
from resource import getrusage, RUSAGE_SELF
from runpy import run_path
from time import monotonic

from flint import fmpz
from sympy import Symbol, cyclotomic_poly, divisors, sieve

N = 231**2
Q = 11
DEGREE_PRIMES = (3, 7, 11)
ANCHORS = (3, 63, 147, 441)
EXPECTED_LOW = {
    3: [],
    63: [(127, 1)],
    147: [(11173, 1), (215797, 1)],
    441: [(7057, 1), (22051, 1)],
}
RESIDUAL_SIGNS = {3: -1, 63: 1, 147: -1, 441: -1}
LOCAL_ROWS = {
    127: (63, 17, 28, -106719),
    7057: (441, 1675, 169, -53359),
    11173: (147, 8912, 2727, -53359),
    22051: (441, 22049, 11986, -53359),
    215797: (147, 48238, 179517, 1),
}
LOCAL_SHA256 = '1f316f4a38f399338a3e56f3900b1706c52a19fcaa819632ade51f8c5aea425b'
TENSOR_SHA256 = '3aeb4b281f2195439d982e22b2e7f333afeb312ea118f28ef8ff38ecaef9ed30'


def strip(x, p):
    count = 0
    while x % p == 0:
        x //= p
        count += 1
    return x, count


def product_tree(values):
    if not values:
        return fmpz(1)
    while len(values) > 1:
        values = [a * b for a, b in zip(values[::2], values[1::2])] + (
            values[-1:] if len(values) % 2 else [])
    return values[0]


def sign11(a):
    u = pow(int(a % Q), (Q - 1) // 2, Q)
    assert u in (1, Q - 1)
    return 1 if u == 1 else -1


def marked_low_part(W, primes, prime_product):
    # Detect all marked support simultaneously. The gcd is squarefree;
    # valuations are then obtained by exact division from W itself.
    h = W.gcd(prime_product)
    found = []
    for p in primes:
        if h == 1:
            break
        if h % p == 0:
            h //= p
            W, v = strip(W, p)
            found.append((p, v))
    assert h == 1 and W.gcd(prime_product) == 1
    return W, found


def check_original_coordinate(file):
    assert sha256(file.read_bytes()).hexdigest() == LOCAL_SHA256
    h = run_path(str(file))
    for p, (d, root, unit, disc_v) in LOCAL_ROWS.items():
        e, P = h['powers'](N, p)
        F = h['F']
        H = F([int(e == 0)] + [pow(i, -1, p) for i in range(1, N//P+1)], p)
        X = F([0, 1], p)
        g = H.gcd(X.pow_mod(N, H)-1)
        if not g(1):
            g //= X-1
        assert g == X-root and pow(root, d, p) == 1
        assert all(pow(root, d//q, p) != 1 for q in (3, 7, 11) if d%q == 0)
        assert h['group_depth'](N, p, e, g, 2) == (1, unit)
        assert 1-(N-1)*e == disc_v
        print('independent full stationary gcd and depth', p, root, d, unit, disc_v, flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('tensor_helper', type=Path)
    parser.add_argument('--bound', type=int, default=10**6)
    parser.add_argument('--local-helper', type=Path)
    args = parser.parse_args()
    assert sha256(args.tensor_helper.read_bytes()).hexdigest() == TENSOR_SHA256
    t = monotonic()
    h = run_path(str(args.tensor_helper))
    h['small_controls']()
    assert 6 * 2**15 < 4*N < 7 * 2**15
    L = lcm(*range(1, N + 1))
    ds = [int(d) for d in divisors(N) if d > 1 and d % Q != 0]
    assert ds == [3, 7, 9, 21, 49, 63, 147, 441]
    W = {}
    # The mod-11 coefficient band is H_3, whose roots are 0,1,3.
    assert Q**4 * 3 <= N < Q**4 * 4
    assert [x for x in range(Q) if (2*x**3+3*x**2+6*x) % Q == 0] == [0, 1, 3]
    x = Symbol('X')
    for d in ds:
        w, j = h['norm'](d, (h['harmonic'](N, d, L), h['Z']([1])))
        h['modular_packet_controls'](N, d, (w, j), L)
        assert w > 0
        stripped = w
        for p in DEGREE_PRIMES:
            stripped, v = strip(stripped, p)
            assert v % 2 == 0 and (p != Q or v == 0)
        phi = cyclotomic_poly(d, x, polys=True)
        assert sign11(stripped) == sign11(phi.eval(1) * phi.eval(3))
        W[d] = stripped
        print('packet', d, w.bit_length(), int(stripped % Q), sign11(stripped), h['digest'](w), flush=True)

    collisions = [(a, b, int(g)) for a, b in combinations(ds, 2) if (g := W[a].gcd(W[b])) > 1]
    assert collisions == [(7, 21, 43)]
    print('exact pairwise gcds', len(list(combinations(ds, 2))), 'nontrivial', collisions, flush=True)
    assert [d for d in ds if sign11(W[d]) == -1] == [3, 7, 21, 63, 147, 441]
    for d in (7, 21):
        residue, v = strip(W[d], 43)
        assert v == 1 and sign11(residue) == 1
    # All testable signs are lost by multiplying the complete 11-free packet subtotal.
    assert (prod(sign11(w) for w in W.values())) == 1
    primes = [int(p) for p in sieve.primerange(2, args.bound+1)
              if p not in DEGREE_PRIMES and sign11(p) == -1]
    P = product_tree([fmpz(p) for p in primes])
    print('marked primes up to bound', args.bound, len(primes), P.bit_length(), flush=True)
    lower_bound = 0
    explicit = []
    for d in ANCHORS:
        residual, seen = marked_low_part(W[d], primes, P)
        print('anchor', d, 'low marked valuations', seen, 'residual sign', sign11(residual), flush=True)
        assert sign11(W[d]) == -1
        explicit.extend(p for p, v in seen if v % 2)
        lower_bound += sum(v % 2 for _, v in seen) + (sign11(residual) == -1)
        if args.bound == 10**6:
            assert (sign11(residual), seen) == (RESIDUAL_SIGNS[d], EXPECTED_LOW[d])
    assert len(explicit) == len(set(explicit))
    if args.bound == 10**6:
        assert lower_bound == 8 and len(explicit) == 5
    if args.local_helper:
        check_original_coordinate(args.local_helper)
    print('distinct full odd-valuation witnesses: at least', lower_bound,
          'explicit', sorted(explicit), 'outside bound', lower_bound-len(explicit),
          round(monotonic()-t, 3), getrusage(RUSAGE_SELF).ru_maxrss, flush=True)


if __name__ == '__main__':
    main()
