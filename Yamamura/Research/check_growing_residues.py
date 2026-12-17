"""Check the finite first-digit and squareclass tables in growing-one-residue.md."""
from bisect import bisect_left, bisect_right
from math import gcd, isqrt, lcm, prod


def primes_to(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p) // p + 1)
    return [p for p in range(n+1) if sieve[p]]


def sign(x, p):
    a = pow(x, p // 2, p)
    assert a in (0, 1, p - 1)
    return -1 if a == p - 1 else a


def digits(Y):
    for r in primes_to(Y):
        b = r
        while b <= Y:
            if 8 % b:
                yield r, b
            b *= r


def check_digit_table(Y, lo, hi, u, rows):
    # Every j is tested, even when it is not attained by an odd square.
    minimum, count = len(rows), 0
    for r, b in digits(Y):
        for j in range(1, r):
            hits = 0
            for p, e, d, x in rows[b]:
                assert 2*p**e <= lo <= hi < 3*p**e and u % d == 0
                assert pow(x, b, p) == 1 and pow(x, d, p) == pow(2, d, p)
                hits += sign(3*(1+2*pow(x, b//r*j, p)), p) == -1
            assert hits, (b, j)
            minimum = min(minimum, hits)
            count += 1
    print("first digits", count, "minimum witnesses", minimum)


def small():
    rows = {
        3: [(103, 38, 34, 46), (1543, 24, 514, 861)],
        5: [(2141, 23, 428, 997), (4391, 21, 878, 1263)],
        7: [(4397, 21, 628, 3480)],
        9: [(6733, 20, 748, 4639)],
    }
    primes = set(primes_to(6733))
    assert all(p in primes for group in rows.values() for p, *_ in group)
    u, lo = 1417694555596, 3 * 2**254
    hi = 101 * lo // 100
    check_digit_table(9, lo, hi, u, rows)
    # Count a disjoint collection of roots where the theorem applies.
    # m=1 (mod u), and m^2 != 1 (mod 2520).
    period = lcm(2520, u)
    num = 0
    for a in range(1, period, u):
        if (a*a-1) % 2520:
            num += (isqrt(hi)-a)//period - (isqrt(lo-1)-a)//period
    print("small subfamily", num)


def floor_root(a, e, bound):
    left, right = 0, bound + 1
    while right-left > 1:
        mid = (left+right)//2
        if mid**e <= a:
            left = mid
        else:
            right = mid
    return left


def common_intervals(lo, hi, start, stop):
    # 2*p^e <= lo and hi < 3*p^e, using integer endpoints only.
    e = 1
    while 2*start**e <= lo:
        if hi < 3*stop**e:
            yield e, floor_root(hi//3, e, stop)+1, floor_root(lo//2, e, stop)
        e += 1


def rank(words):
    basis = {}
    for x in words:
        while x:
            k = x.bit_length()
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)


def large():
    Y, Z, V = 64, 3000, 6000000
    qs = [p for p in primes_to(Z) if p > Y]
    u, L = 2*prod(qs), lcm(*range(1, Y+1))
    k = 2*(u*L).bit_length()+14
    lo = 3*2**(k-1)
    hi = 101*lo//100
    vs = sorted(q*t for i, q in enumerate(qs) for t in qs[:i] if q*t <= V)
    trial = primes_to(isqrt(2*Y*V+1))
    intervals = list(common_intervals(lo, hi, 6*vs[0]+1, 2*Y*V+1))
    print("k", k, "primes", len(qs), "pairs", len(vs))
    rows, signs = {}, {}
    singular = 0
    moduli = list(range(3, Y+1, 2))+[16, 32, 64]
    for b in moduli:
        rows[b], signs[b] = [], []
        for e, low, high in intervals:
            start = bisect_left(vs, (low-1+2*b-1)//(2*b))
            end = bisect_right(vs, (high-1)//(2*b))
            for v in vs[start:end]:
                p = 2*b*v+1
                if any(p % l == 0 for l in trial if l*l <= p):
                    continue
                d = 2*v if b%2 else v
                x = pow(2, d*pow(d, -1, b), p)
                assert u % d == 0 and 2*p**e <= lo <= hi < 3*p**e
                assert pow(x, b, p) == 1 and pow(x, d, p) == pow(2, d, p)
                word = [sign(3*(1+2*pow(x, j, p)), p) for j in range(b)]
                if 0 in word:
                    singular += 1
                    continue
                assert word[0] == 1
                signs[b].append(word)
                rows[b].append((p, e, d, x))
    print("unit rows", sum(map(len, rows.values())), "singular", singular)
    check_digit_table(Y, lo, hi, u, rows)
    total = 0
    for B in moduli:
        words = [sum((word[j%b] < 0) << (j-1) for j in range(1, B))
                 for b in moduli if B % b == 0 for word in signs[b]]
        pivots = rank(words)
        print("rank", B, len(words), pivots)
        assert pivots == B-1
        total += pivots
    print("pivots", total)
    # One actual degree per nonidentity square residue including zero squares.
    # Fix m = 1 (mod u) and vary m mod B for odd B. Recheck 2^(m^2)
    # directly on an independent negative row for every such degree.
    base = isqrt(lo-1)+1
    checked = 0
    for B in moduli:
        if B % 2 == 0:
            continue
        assert gcd(B, u) == 1
        seen = set()
        for a in range(B):
            j = (a*a-1) % B
            if j == 0 or j in seen:
                continue
            seen.add(j)
            t = (a-1)*pow(u, -1, B) % B
            m = base + (1+u*t-base) % (u*B)
            n = m*m
            assert lo <= n <= hi and m % u == 1 and m % B == a
            p, e, d, x = next(row for b in moduli if B % b == 0
                              for row, word in zip(rows[b], signs[b]) if word[j%b] < 0)
            assert 2*p**e <= n < 3*p**e and (n-1) % d == 0
            assert pow(2, n, p) == (2*pow(x, j, p)) % p
            assert sign(3*(1+pow(2, n, p)), p) == -1
            checked += 1
    print("degree checks", checked)


if __name__ == "__main__":
    small()
    large()
