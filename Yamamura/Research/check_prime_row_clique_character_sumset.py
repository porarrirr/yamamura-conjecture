from itertools import combinations, product
from sympy import factorint, isprime, n_order
from math import gcd, prod


def options(v, edges, weights, budget):
    return {mask for mask in range(1 << v)
            if bin(mask).count("1") % 2 == 0
            and all((i, j) in edges for i, j in combinations(
                [i for i in range(v) if mask >> i & 1], 2))
            and sum(weights[i] for i in range(v) if mask >> i & 1) <= budget}


def labelled(mask, label, v, k):
    return sum(label << (i*k) for i in range(v) if mask >> i & 1)


def reachable(sets):
    out = {0}
    for choices in sets:
        out = {a ^ b for a in out for b in choices}
    return out


def main():
    v, k = 4, 2
    pairs = list(combinations(range(v), 2))
    complete = set(pairs)
    strict = options(v, complete, [1]*v, 2)
    assert 15 not in strict
    assert 15 in reachable([{0, (1<<i) | (1<<j)} for i,j in pairs])
    # All 64 graphs: every allowed row is in the linear edge span, but not conversely.
    count = 0
    for bits in range(1 << len(pairs)):
        edges = {e for i,e in enumerate(pairs) if bits >> i & 1}
        for budget in range(5):
            a = options(v, edges, [1]*v, budget)
            b = options(v, complete, [1,2,1,2], budget)
            sets = [{labelled(x, 1, v, k) for x in a},
                    {labelled(x, 3, v, k) for x in b}]
            direct = {x ^ y for x,y in product(*sets)}
            assert reachable(sets) == direct
            span = reachable([{0, labelled((1<<i)|(1<<j), 1, v, k)} for i,j in edges]
                             + [{0, labelled((1<<i)|(1<<j), 3, v, k)} for i,j in complete])
            assert direct <= span
            # Nonnegative coordinate weighted coverage necessary for every reachable vector.
            for target in direct:
                assert bin(target).count("1") <= sum(max(bin(x & target).count("1") for x in ss) for ss in sets)
            count += 1
    s, p = 1341, 1798309
    n = s*s
    k = n.bit_length()-1
    assert 6*(1<<k) <= 4*n < 7*(1<<k)
    assert s == 9*149 and isprime(p) and p > n
    ds = [22201,66603,199809,599427]
    for d in ds:
        assert n % d == 0
        rad = prod(factorint(d))
        b = int(n_order(p, rad)); f = int(n_order(p,d))
        J = d//gcd(d,pow(p,b,d)-1)
        assert (b,J,f) == (37,149,5513)
    w = 150*5513
    assert 2*w <= n < 3*w
    assert options(4, complete, [w]*4, n) == strict
    print(f'PASS: {count} graph/budget cases, strict span example; actual conductor capacity n={n}, p={p}, w={w}')

if __name__ == '__main__':
    main()
