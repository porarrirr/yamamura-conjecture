"""Exact finite rank tests for mixed-residue-support.md. Run without -O."""
from bisect import bisect_left, bisect_right
from math import gcd, isqrt, lcm, prod


def primes_to(limit):
    table = bytearray(b"\1") * (limit+1)
    table[:2] = b"\0\0"
    for p in range(2, isqrt(limit)+1):
        if table[p]:
            table[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p, yes in enumerate(table) if yes]


def integer_root(a, e, bound):
    left, right = 0, bound+1
    while right-left > 1:
        m = (left+right)//2
        if m**e <= a:
            left = m
        else:
            right = m
    return left


def intervals(lo, hi, start, bound):
    # hi/3 < p^e <= lo/2. Cap both floor roots at the same upper bound.
    e = 1
    while 2*start**e <= lo:
        if hi < 3*bound**e:
            yield e, integer_root(hi//3, e, bound)+1, integer_root(lo//2, e, bound)
        e += 1


def prime(n, trial):
    for p in trial:
        if p*p > n:
            break
        if not n % p:
            return False
    return True


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            bit = x.bit_length()
            if bit not in basis:
                basis[bit] = x
                break
            x ^= basis[bit]
    return len(basis)


def conductor_example():
    # Fixed degree n = (r*s)^2. Each modulus d below is unitary in B = 24.
    pairs = [(8, 149), (8, 167), (3, 5767), (24, 8137), (24, 10547),
             (8, 14837), (24, 24569), (24, 24637)]
    lo = 3*2**1251
    hi = 101*lo//100
    u = lcm(*(v for _, v in pairs))
    start = isqrt(isqrt(lo-1))+1

    def find_prime(a):
        # Every prime factor then has 5^69 dividing its predecessor.
        step = u*5**69
        t = ((a-1)*pow(step, -1, 192))%192
        x = start + (1+step*t-start)%(192*step)
        while 1000*x <= 1001*start:
            assert (x-1)%step == 0 and x%192 == a and x < 5**138
            y = pow(2, (x-1)//5, x)
            if pow(y, 5, x) == 1 and gcd(y-1, x) == 1:
                return x
            x += 192*step
        raise AssertionError("no certificate")

    r, s = find_prime(17), find_prime(25)
    n = (r*s)**2
    assert r != s and lo <= n <= hi
    lengths = [r**i*s**j for i in range(3) for j in range(3) if i+j]
    labels = [(a-1)//8%24 for a in lengths]
    assert labels == [3, 6, 2, 5, 8, 12, 15, 18]
    assert all(len({j%d for j in labels+[0]}) < 9 for d in (3, 8))
    words = []
    for d, v in pairs:
        b = d if d%2 else 8*d
        p = 1+2*b*v
        assert prime(p, primes_to(isqrt(p)))
        w = 1
        while 2*p*w <= lo:
            w *= p
        assert w > 1 and 2*w <= lo <= hi < 3*w
        h = 2*v if d%2 else v
        x = pow(2, h*pow(h, -1, b), p)
        assert pow(x, b, p) == 1 and pow(x, h, p) == pow(2, h, p)
        word = 0
        for i, (a, j) in enumerate(zip(lengths, labels)):
            value = pow(2, a, p)
            assert (a-1)%h == 0 and value == 2*pow(x, 8*j, p)%p
            sign = pow(3*(value+1), p//2, p)
            assert sign in (1, p-1)
            word |= (sign == p-1) << i
        words.append(word)
    assert rank(words) == 8
    print("r", r, "s", s, "degree bits", n.bit_length(), "words", words)


def main():
    assert __debug__
    conductor_example()
    Y, Z, V = 72, 5500, 30250000
    qs = [q for q in primes_to(Z) if q > Y]
    Q = prod(qs)
    vs = sorted(q*r for i, q in enumerate(qs) for r in qs[:i] if q*r <= V)
    k = 2*(8*Q*lcm(*range(1, Y+1))).bit_length()+14
    lo = 3*2**(k-1)
    hi = 101*lo//100
    print("k", k, "auxiliary primes", len(qs), "cofactors", len(vs))
    bound = 16*Y*V+1
    trial = primes_to(isqrt(bound))
    bands = list(intervals(lo, hi, 6*vs[0]+1, bound))
    rows = {}
    tested = primes = singular = imprimitive = 0
    for d in range(2, Y+1):
        b = d if d%2 else 8*d
        factors = [r for r in trial if r <= b and b%r == 0]
        rows[d] = []
        for e, low, high in bands:
            first = bisect_left(vs, (low-1+2*b-1)//(2*b))
            last = bisect_right(vs, (high-1)//(2*b))
            for v in vs[first:last]:
                p = 1+2*b*v
                tested += 1
                if not prime(p, trial):
                    continue
                primes += 1
                h = 2*v if d%2 else v
                x = pow(2, h*pow(h, -1, b), p)
                assert 2*p**e <= lo <= hi < 3*p**e and (2*Q)%h == 0
                assert pow(x, b, p) == 1 and pow(x, h, p) == pow(2, h, p)
                if any(pow(x, b//r, p) == 1 for r in factors):
                    imprimitive += 1
                    continue
                z = pow(x, 8, p)
                signs = [pow(3*(1+2*pow(z, j, p)), p//2, p) for j in range(d)]
                if 0 in signs:
                    singular += 1
                    continue
                assert signs[0] == 1 and set(signs) <= {1, p-1}
                if d%6 == 0:
                    assert signs[d//2] == signs[0] and signs[d//3] == signs[2*d//3]
                rows[d].append((p, e, h, z, [s == p-1 for s in signs]))
    print("candidates", tested, "primes", primes, "imprimitive", imprimitive,
          "singular", singular, "retained", sum(map(len, rows.values())))
    base = isqrt(lo-1)+1
    total = deficient = checked = 0
    for B in range(2, Y+1):
        divisors = [d for d in rows if B%d == 0 and gcd(d, B//d) == 1]
        raw = [(d, row) for d in divisors for row in rows[d]]
        words = [sum(row[4][j%d] << (j-1) for j in range(1, B)) for d, row in raw]
        top = rank(word for word, (d, _) in zip(words, raw) if d == B)
        full = rank(words)
        print("modulus", B, "single", top, "all", full, "rows", len(words))
        assert full == B-1 and (B%6 or top <= B-3)
        total += full
        deficient += top < full
        # Every attainable label, using a genuine odd square and full exponent.
        seen = {0}
        for a in range(1, 8*B, 2):
            j = ((a*a-1)//8)%B
            if j in seen:
                continue
            seen.add(j)
            t = ((a-1)*pow(Q, -1, 8*B))%(8*B)
            m = base + (1+Q*t-base)%(8*B*Q)
            n = m*m
            assert lo <= n <= hi and m%(8*B) == a and m%Q == 1
            d, (p, e, h, z, _) = next((d, row) for d, row in raw if row[4][j%d])
            assert (n-1)%h == 0 and 2*p**e <= n < 3*p**e
            r = pow(2, n, p)
            assert r == 2*pow(z, j, p)%p and pow(3*(r+1), p//2, p) == p-1
            checked += 1
    print("pivots", total, "single deficient", deficient, "degree checks", checked)


if __name__ == "__main__":
    main()
