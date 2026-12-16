"""Exact binary-rank controls for short-window-binary-rank.md. Python 3.12."""

from fractions import Fraction
from math import gcd, isqrt, lcm, log, prod


def factors(n):
    q = 2
    while q*q <= n:
        while n % q == 0:
            yield q
            n //= q
        q += 1
    if n > 1:
        yield n


def order_two(p):
    d = p-1
    for q in factors(p-1):
        if pow(2, d//q, p) == 1:
            d //= q
    return d


def in_band(p, lo, hi):
    # Float gives only a starting guess. Correct it in both directions.
    e = max(0, int(log(lo) / log(p)))
    power = p**e
    while 2 * power > lo:
        power //= p
        e -= 1
    while 2 * power * p <= lo:
        power *= p
        e += 1
    return e > 0 and 2 * power <= lo <= hi < 3 * power


def row(p, d, m):
    signs = []
    for t in range(d):
        n = ((m + 2*t) % d)**2 % d
        sym = pow(3*(1 + pow(2, n, p)), (p-1)//2, p)
        assert sym in (1, p-1)
        signs.append(int(sym != 1))
    return signs


def rectangle(signs):
    # Compare coordinate 0 with each other coordinate. XOR all 2^k corners.
    d = len(signs)
    primes = list(factors(d))
    for t in range(1, d):
        if gcd(t, d) != 1:
            continue
        box = [0]
        for q in primes:
            step = (d//q) * pow(d//q, -1, q) * t % d
            box += [(v+step) % d for v in box]
        if sum(signs[v] for v in box) % 2:
            return t, box
    return None


def check_mixed_signs():
    primes = [q for q in range(11, 252) if next(factors(q)) == q]
    assert len(primes) == 50
    product = prod(primes)
    modulus = 6*product
    target = 3*product
    for i, q in enumerate(primes):
        u = modulus // q
        target += (2 if i % 2 else -2) * u * pow(u, -1, q)
    start = 319*2**100000
    m = start + (target-start) % modulus
    assert m % 6 == 3
    assert all(m % q == (2 if i % 2 else q-2) for i, q in enumerate(primes))
    n = m*m
    top = 1 << (n.bit_length()-1)
    assert 6*top < 4*n < 7*top
    detected = []
    for p in range(7, 45000, 8):
        if next(factors(p)) != p:
            continue
        d = (p-1)//2
        if prod(set(factors(d))) != d or not set(factors(d)) <= set(primes):
            continue
        if pow(51, d, p) != p-1 or not in_band(p, n, n):
            continue
        assert (n-4) % d == 0 and pow(2, n, p) == 16
        assert pow(3*(1 + pow(2, n, p)), d, p) == p-1
        detected.append(p)
    assert detected == [1559, 7487, 11447]
    assert m % 19 == 2 and m % 41 == 39
    print("mixed-sign detectors", detected)

    # A genuine loss. Force a single missing factor, still in the same bands.
    target -= (target % 197) * (modulus//197) * pow(modulus//197, -1, 197)
    other = start + (target-start) % modulus
    assert other % 6 == 3 and other % 197 == 0
    u = other*other
    assert 6*top < 4*u < 7*top
    missing = [q for q in primes if (u-4) % q]
    assert missing == [197]
    load = {q: sum((p-1) % (2*q) == 0 for p in detected) for q in primes}
    assert max(q*c for q, c in load.items()) == 197
    loss = sum(Fraction(197, q) for q in missing)
    assert loss == 1 < len(detected)
    signs = []
    for p in detected:
        assert in_band(p, u, u)
        chi = pow(3*(1 + pow(2, u, p)), (p-1)//2, p)
        assert chi in (1, p-1)
        signs.append(1 if chi == 1 else -1)
    assert signs == [-1, 1, -1] and signs.count(-1) >= len(detected)-loss
    print("missing", missing, "cost", loss, "signs", signs)


def main():
    check_mixed_signs()
    m = 319*2**100000+1
    H = 69320
    n0, n1 = m*m, (m+2*(H-1))**2
    top = 1 << (n0.bit_length()-1)
    assert 6*top < 4*n0 <= 4*n1 < 7*top
    selected = {}
    for p in range(7, 45000, 8):
        if next(factors(p)) != p or not in_band(p, n0, n1):
            continue
        d = order_two(p)
        if d <= isqrt(p) or d in selected or prod(set(factors(d))) != d:
            continue
        signs = row(p, d, m)
        trial = rectangle(signs)
        assert trial, (p, d)
        selected[d] = (p, signs, trial)
    candidates = len(selected)
    kept = {}
    for d in sorted(selected):
        if sum(kept)+d > H:
            break
        kept[d] = selected[d]
    selected = kept
    print("eligible periods", candidates)
    W = sum(selected)
    assert W <= H, W
    # Lift individual boxes to the common period, verifying all missing coordinates.
    D = lcm(*selected)
    for d, (_, signs, (t, box)) in selected.items():
        lift = (D//d) * pow(D//d, -1, d)
        lifted = [(x*lift) % D for x in box]
        assert len(set(lifted)) == len(box)
        for other, (_, row_bits, _) in selected.items():
            if other == d or other % d:
                assert sum(row_bits[x % other] for x in lifted) % 2 == int(other == d)
        print("p, period, rectangle parameter, corners", selected[d][0], d, t, len(box))
    basis = {}
    for d, (_, bits, _) in selected.items():
        # Least significant bit is the first index in the progression.
        pattern = sum(b << i for i, b in enumerate(bits))
        reps = (W+d-1)//d
        v = (pattern * ((1 << (reps*d))-1) // ((1 << d)-1)) & ((1 << W)-1)
        while v:
            col = (v & -v).bit_length()-1
            if col not in basis:
                basis[col] = v
                break
            v ^= basis[col]
        assert v
    assert candidates == 39 and len(basis) == len(selected) == 25
    assert W == 66171 and len(str(D)) == 60
    assert sorted(basis) == list(range(len(selected)))
    print("rank", len(basis), "sum of periods", W, "lcm", D)
    print("pivot indices", sorted(basis))


if __name__ == "__main__":
    main()
