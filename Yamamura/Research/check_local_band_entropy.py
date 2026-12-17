"""Finite checks for §§2–4 and §9 of local-signed-concentration.md, Python 3.12.

The input is a small table with the CRT and order conditions. No
asymptotic prime count or limiting threshold is tested.
"""
from collections import Counter, defaultdict
from math import fsum, isqrt, log

H = 8192
BASE = isqrt(13 << 6004)
FIRST = BASE + 1 + (BASE & 1)
N = [(FIRST + 30 * i) ** 2 for i in range(H)]


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def table():
    assert 12 << 6004 <= N[0] <= N[-1] < 14 << 6004
    assert FIRST % 2 and FIRST > 1284239
    pool = defaultdict(list)
    for r in filter(prime, range(7, 68)):
        for s in filter(prime, range(131, 1232)):
            for j in (1, 3, 5, 15):
                p = 1 + 2 * j * r * s
                if p % 8 != 7 or s * s <= p or not prime(p):
                    continue
                if any(pow(2, (p - 1) // q, p) == 1 for q in (r, s)):
                    continue
                power, e = 1, 0
                while power * p <= N[0]:
                    power *= p
                    e += 1
                if e and 2 * power < N[0] and N[-1] < 3 * power:
                    pool[r, s].append((p, j, e))
    edges = {key: min(v) for key, v in pool.items()}
    assert (len(edges), sum(map(len, pool.values()))) == (22, 23)
    assert len({p for p, _, _ in edges.values()}) == len(edges)
    return edges


def sign(p, n):
    a = pow(3 * (pow(2, n, p) + 1), (p - 1) // 2, p)
    assert a in (1, p - 1)
    return 1 if a == 1 else -1


def edge_values(r, s, p, j):
    # Odd order divides j*r*s. The first coordinate is fixed even at j=1.
    h = j * r * s

    def proj(q):
        return h // q * pow(h // q, -1, q)

    a, b, c = N[0] * proj(j) % h, proj(r), proj(s)
    residues = [(n % r, n % s) for n in N]
    assert all((a + b*x + c*y - n) % h == 0
               for (x, y), n in zip(residues, N))
    # Also include pairs of marginal labels that occur at different indices.
    xs, ys = {x for x, _ in residues}, {y for _, y in residues}
    values = {(x, y): sign(p, (a + b*x + c*y) % h) for x in xs for y in ys}
    assert all(values[residues[i]] == sign(p, N[i])
               for i in (0, 1, 31, H//2, H-1))
    # Check the two-binomial character sum on all residues of s.
    rows = []
    for x in range(r):
        bits = sum(1 << y for y in range(s) if sign(p, (a+b*x+c*y) % h) > 0)
        for other in rows:
            z = s - 2 * (bits ^ other).bit_count()
            # Weil bound with the zero term removed.
            assert (max(0, abs(z) * ((p-1)//s) - 1))**2 <= (2*((p-1)//s)-1)**2 * p
        rows.append(bits)
    return values, [values[t] for t in residues], r*(r-1)//2


def entropy(freq):
    n = freq.total()
    return log(n) - fsum(v*log(v) for v in freq.values()) / n


def check_blocks(primes):
    # Every root is now divisible by 15. Group the conductors by d/gcd(d,n/225).
    first, a = FIRST + 28, 225
    assert first % 15 == 0 and 12 << 6004 <= first**2
    last_n = (first + 30 * (H-1))**2
    assert last_n < 14 << 6004
    assert all(2*p**e < first**2 and last_n < 3*p**e for p, e in primes)
    divisors = [k for k in range(1, a+1) if a % k == 0]
    ranks = Counter()
    worst = len(primes)
    for i in range(H):
        h = (first + 30*i)**2 // a
        bits = dict.fromkeys(divisors, 0)
        for p, e in primes:
            x = pow(2, h % (p-1), p)
            for k in divisors:
                t = pow(3*(1 + pow(x, k, p)), (p-1)//2, p)
                assert t in (1, p-1)
                bits[k] = 2*bits[k] + (t == p-1)
        # Successive divisor inversion in F_2 recovers the disjoint blocks.
        for k in divisors:
            for j in divisors:
                if j < k and k % j == 0:
                    bits[k] ^= bits[j]
        weights = [0]
        for v in bits.values():
            weights.extend([x ^ v for x in weights])
        ranks[len(set(weights)).bit_length()-1] += 1
        worst = min(worst, min(v.bit_count() for v in weights[1:]))
    assert ranks == {9: H} and worst == 1
    print("block ranks, minimum subproduct weight:", dict(ranks), worst)


def check():
    edges = table()
    rows = sorted({r for r, s in edges})
    cols = sorted({s for r, s in edges})
    assert (len(rows), len(cols)) == (14, 21)
    data = {e: edge_values(*e, p, j) for e, (p, j, _) in edges.items()}
    print("edges, correlation checks:", len(edges), sum(v[2] for v in data.values()))
    patterns = list(zip(*(v[1] for v in data.values())))
    counts = Counter(patterns)
    assert len(counts) == H - 8 and max(counts.values()) == 2
    print("distinct patterns, largest multiplicity:", len(counts), max(counts.values()))
    # Two more primes in the common second band separate the last eight pairs.
    extras = ((367, 705), (1327, 579))
    for p, e in extras:
        assert prime(p) and p % 8 == 7 and 2*p**e < N[0] and N[-1] < 3*p**e
    extended = {v + tuple(sign(p, n % (p-1)) for p, _ in extras)
                for n, v in zip(N, patterns)}
    assert len(extended) == H
    print("distinct patterns after two more primes:", len(extended))
    print("minimum distance from first:", min(
        sum(x != y for x, y in zip(patterns[0], v)) for v in patterns[1:]))
    tot = list(map(sum, patterns))
    assert max(tot) == len(edges) - 6
    print("least number of detectors:", (len(edges)-max(tot))//2)
    # Follow one conditioning path for positive bias.
    group = [i for i, z in enumerate(tot) if z >= 8]
    print("bias >= 8/22:", len(group))
    for _ in range(6):
        columns = {s: Counter(N[i] % s for i in group) for s in cols}
        size = len(group)
        # The extra log(number of columns) cancels from the score change.
        initial = fsum(map(entropy, columns.values())) / len(cols)
        coll = fsum(v*v for c in columns.values() for v in c.values())
        assert -initial <= log(coll / (size*size*len(cols))) + 1e-10
        scores = {}
        for r in rows:
            mu = Counter(N[i] % r for i in group)
            gap = 0
            for s in cols:
                if (r, s) not in edges:
                    continue
                f, vals, _ = data[r, s]
                gap += size * sum(vals[i] for i in group)
                gap -= sum(u*v*f[x, y] for x, u in mu.items()
                           for y, v in columns[s].items())
            scores[r] = gap / (size*size*len(cols))
        r = max(rows, key=scores.get)
        if scores[r] <= 0:
            break
        t = scores[r] / 5
        parts = defaultdict(list)
        for i in group:
            parts[N[i] % r].append(i)
        b0 = log(sum(cols))
        gains = []
        for sub in parts.values():
            new = fsum(entropy(Counter(N[i] % s for i in sub))
                       for s in cols) / len(cols)
            gains.append((initial-new, len(sub)/size, sub))
        assert fsum(g*w for g, w, sub in gains) >= 3*t*t - 1e-10
        choices = [(len(sub), g, sub) for g, w, sub in gains
                   if g >= t*t and t*t <= w*b0*len(parts)]
        assert choices
        _, gain, group = max(choices)
        print("row, size change, gain:", r, size, len(group), round(gain, 6))
        if len(group) == 1:
            break

    check_blocks([(p, e) for p, _, e in edges.values()] + list(extras))


if __name__ == "__main__":
    check()
