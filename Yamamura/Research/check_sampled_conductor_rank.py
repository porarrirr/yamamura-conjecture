"""Exact single-degree sign checks. Standard CPython with asserts enabled."""
from math import isqrt, lcm, log


def primes_to(limit):
    table = bytearray(b"\1") * (limit+1)
    table[:2] = b"\0\0"
    for p in range(2, isqrt(limit)+1):
        if table[p]:
            table[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(2, limit+1) if table[p]]


def passes_trial_division(n, trial):
    for p in trial:
        if p*p > n:
            break
        if not n%p:
            return False
    return True


def divisors(smooth, cap):
    # All v <= cap dividing lcm(1,...,smooth) and prime to 3.
    out = [1]
    for p in primes_to(smooth):
        if p == 3:
            continue
        power = p
        before = len(out)
        while power <= smooth:
            out.extend(a*power for a in out[:before] if a*power <= cap)
            power *= p
    return sorted(out)


def choose_prime(lo, hi, u, b):
    root = lo-1
    for _ in range(4):
        root = isqrt(root)
    root += 1
    step = u*2**450
    start = root+(1+step*pow(step, -1, b)-root)%(b*step)
    trial = primes_to(10000)
    r = start
    while r**16 <= hi:
        if passes_trial_division(r, trial):
            assert r%u == 1 and r%b == 2 and lo <= r**16 <= hi
            assert (r-1)%2**450 == 0 and r < 2**900
            if pow(227, (r-1)//2, r) == r-1:
                return r
        r += b*step
    raise AssertionError("no prime certificate")


def sample(lo, hi, b, vs, count):
    trial = primes_to(isqrt(1+2*b*max(vs)))
    positive, negative = [], []
    for v in vs:
        p = 1+2*b*v
        if pow(2, p-1, p) != 1:
            continue
        # Floating point supplies a starting guess only.
        a = int(log(lo//2)/log(p))
        power = p**a
        while 2*power > lo:
            a -= 1
            power //= p
        while 2*power*p <= lo:
            a += 1
            power *= p
        if not a or hi >= 3*power or not passes_trial_division(p, trial):
            continue
        x = pow(2, 2*v*pow(2*v, -1, b), p)
        if pow(x, b//3, p) == 1 or pow(2, b, p) == p-1:
            continue
        assert pow(x, b, p) == 1 and pow(x, 2*v, p) == pow(2, 2*v, p)
        signs = [pow(3*(1+2*pow(x, (2**i-1)%b, p)), p//2, p)
                 for i in range(17)]
        assert signs[0] == 1 and set(signs) <= {1, p-1}
        row = (p, a, x, signs)
        (negative if signs[16] != 1 else positive).append(row)
        if len(positive) >= count-1 and negative:
            return positive[:count-1]+negative[:1]
    raise AssertionError((len(positive), len(negative)))


def distances(words):
    # Walsh transform of the row histogram at every possible column subset.
    freq = [0]*(1 << 16)
    for word in words:
        freq[word] += 1
    h = 1
    while h < len(freq):
        for i in range(0, len(freq), 2*h):
            for j in range(i, i+h):
                x, y = freq[j], freq[j+h]
                freq[j], freq[j+h] = x+y, x-y
        h *= 2
    return [(len(words)-x)//2 for x in freq]


def rank(words):
    basis = {}
    for word in words:
        while word:
            i = word.bit_length()
            if i not in basis:
                basis[i] = word
                break
            word ^= basis[i]
    return len(basis)


def universal_table(lo, hi, u, b, rows):
    # For odd b, multiplication by 2 permutes the labels in section 7.
    table = []
    for p, e, x, _ in rows:
        assert 2*p**e <= lo <= hi < 3*p**e
        assert pow(x, b, p) == 1 and pow(x, u, p) == pow(2, u, p)
        signs = [pow(3*(1+2*pow(x, j, p)), p//2, p) for j in range(b)]
        assert signs[0] == 1 and set(signs) <= {1, p-1}
        table.append(sum((ch == p-1) << j for j, ch in enumerate(signs)))
    assert rank(table[:-1]) == b-2 and rank(table) == b-1
    low = isqrt(lo-1)+1
    high = isqrt(hi)
    first, last = (low-1+u-1)//u, (high-1)//u
    num = sum((last-j)//b - (first-1-j)//b for j in range(b) if (1+u*j)**2%b != 1)
    assert num > 10**1964
    print("table ranks", rank(table[:-1]), rank(table), "root count bits", num.bit_length())


def invisible_product(lo, hi, u, b, rows):
    # q has order 18 modulo 81. No change to the 300 testing primes.
    left, right = 1, 2**770
    assert left**18 < lo <= right**18
    while right-left > 1:
        mid = (left+right)//2
        if mid**18 < lo:
            left = mid
        else:
            right = mid
    step = u*2**400
    q = right+(1+7*pow(step, -1, b)*step-right)%(b*step)
    trial = primes_to(20000)
    while q**18 <= hi:
        if passes_trial_division(q, trial) and pow(227, (q-1)//2, q) == q-1:
            break
        q += b*step
    n = q**18
    assert lo <= n <= hi and q < 2**800 and q%b == 8 and q%step == 1
    assert pow(227, (q-1)//2, q) == q-1
    print("second prime", q)
    columns = [0]*18
    for s, (p, e, x, _) in enumerate(rows):
        assert 2*p**e <= n < 3*p**e
        prev = 1
        for i in range(1, 19):
            w = pow(2, q**i, p)
            assert w == 2*pow(x, (8**i-1)%b, p)%p
            ch = pow(3*(1+w), p//2, p)
            assert ch in (1, p-1)
            columns[i-1] |= (ch != prev) << s
            prev = ch
        assert prev == 1 and w == 2
    sums = [0]
    for col in columns:
        sums += [v ^ col for v in sums]
    assert rank(columns) == 17 and sums[-1] == 0
    mini = min(v.bit_count() for v in sums[1:-1])
    maxi = max(v.bit_count() for v in sums[1:-1])
    assert (mini, maxi) == (112, 188)
    print("second proper min/max", mini, maxi, "full", sums[-1].bit_count())
    p, e = 1663, 1277
    assert p in trial and all(row[0] != p for row in rows)
    assert 2*p**e <= n < 3*p**e and pow(3*(1+pow(2, n, p)), p//2, p) == p-1
    print("outside witness", p, e)


def main():
    b, k, count = 81, 16*854, 300
    lo = 3*2**(k-1)
    hi = 101*lo//100
    vs = divisors(220, 12000000)
    rows = sample(lo, hi, b, vs, count)
    u = lcm(*((p-1)//b for p, *_ in rows))
    r = choose_prime(lo, hi, u, b)
    print("candidates", len(vs), "lcm bits", u.bit_length(), "r", r)
    print("degree bits", (r**16).bit_length(), "tests", len(rows),
          "range", min(w[0] for w in rows), max(w[0] for w in rows))
    assert len({w[0] for w in rows}) == count
    words = []
    for p, e, x, signs in rows:
        assert 2*p**e <= lo <= r**16 <= hi < 3*p**e
        word = 0
        for i in range(1, 17):
            value = pow(2, r**i, p)
            assert value == 2*pow(x, (2**i-1)%b, p)%p
            assert pow(3*(1+value), p//2, p) == signs[i]
            # R_{r^i} = V_{r^i}/V_{r^(i-1)}.
            word |= (signs[i] != signs[i-1]) << (i-1)
        words.append(word)
    assert all(w.bit_count()%2 == 0 for w in words[:-1])
    assert words[-1].bit_count()%2 == 1
    d = distances(words)
    print("proper min/max", min(d[1:-1]), max(d[1:-1]), "full", d[-1])
    assert d[0] == 0 and d[-1] == 1
    assert 3*min(d[1:-1]) >= count and 3*max(d[1:-1]) <= 2*count
    universal_table(lo, hi, u, b, rows)
    invisible_product(lo, hi, u, b, rows)


if __name__ == "__main__":
    main()
