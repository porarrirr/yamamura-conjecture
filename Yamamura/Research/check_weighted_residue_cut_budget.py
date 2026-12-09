import heapq
import math
import sympy as S


def labels(n, modulus, lower, upper):
    ds = lower + upper
    rad = {d: math.prod(S.factorint(d)) for d in ds}
    out = []
    for a in range(1, modulus):
        if math.gcd(a, modulus) != 1:
            continue
        f = {d: int(S.n_order(a, d)) for d in ds}
        ok = {d for d in ds if f[d] % 2 and
              (f[d] // int(S.n_order(a, rad[d])) + 1) * f[d] <= n}
        pairs = [f[d] * f[e] for d in lower if d in ok
                 for e in upper if e in ok]
        if pairs:
            h = a + ((n - a) // modulus + 1) * modulus
            if h % 2 == 0:
                h += modulus
            assert h > n and h % 2 == 1 and h % modulus == a
            out.append((a, min(pairs), h))
    return out


def shortest(modulus, edges, target, multiply=False):
    identity = 1
    start = 1 if multiply else 0
    dist = {identity: start}
    heap = [(start, identity)]
    while heap:
        v, x = heapq.heappop(heap)
        if v != dist[x]:
            continue
        if x == target:
            return v
        for a, cost in edges:
            y = x * a % modulus
            z = v * cost if multiply else v + cost
            if y not in dist or z < dist[y]:
                dist[y] = z
                heapq.heappush(heap, (z, y))
    return None


def strip(n, v):
    for p in S.primerange(2, n + 1):
        while v % p == 0:
            v //= p
    return v


def actual_norms(n):
    x = S.symbols('x')
    l = math.lcm(*range(1, n + 1))
    A = S.Poly(l + sum((l // k) * x**k for k in range(1, n + 1)), x, domain=S.ZZ)
    R = {}
    for d in S.divisors(n)[1:]:
        phi = S.Poly(S.cyclotomic_poly(d, x), x, domain=S.ZZ)
        r = int(S.resultant(phi, A))
        rem = A.rem(phi)
        cols = []
        for _ in range(phi.degree()):
            cols.append([rem.nth(i) for i in range(phi.degree())])
            rem = (rem * S.Poly(x, x, domain=S.ZZ)).rem(phi)
        assert r == int(S.Matrix(cols).det(method='domain-ge')) and r > 0
        R[int(d)] = r
    return R


def main():
    n = 3249
    D = list(map(int, S.divisors(n)[1:]))
    L = labels(n, n, D[:-1], [n])
    a = 4
    assert S.isprime(n + a) and S.n_order(a, 57) == 9 and S.n_order(a, n) == 171
    assert a not in {b for b, _, _ in L}
    assert shortest(n, [(b, 1) for b, _, _ in L], a) == 2
    assert shortest(n, [(b, w-1) for b, w, _ in L], a) == 26
    assert shortest(n, [(b, w) for b, w, _ in L], a) == 28
    exact = shortest(n, [(b, h**(w-1)) for b, w, h in L], a, True)
    assert exact is not None and exact >= (n+1)**26
    assert pow(a, 153, n)*pow(a, 19, n) % n == a
    print('strict arithmetic:', len(L), 'labels; count 2; excess 26; tensor exponent 28;', exact.bit_length(), 'bits')
    for n in [9, 25, 49, 81]:
        R = actual_norms(n)
        D = list(R)
        for i, d in enumerate(D):
            for e in D[i+1:]:
                assert strip(n, math.gcd(R[d], R[e])) == 1
        print('actual', n, len(D), 'norms; no above-degree pair overlap')
        if n in [25, 49]:
            q = 11
            modulus = math.lcm(n, q)
            L = labels(n, modulus, [D[0]], D[1:])
            sign = int(S.legendre_symbol(strip(n, R[D[0]]), q))
            assert sign == -1
            # Encode signs as 1 and 2 in (Z/3Z)^*.
            ed = [(1 if S.legendre_symbol(a, q) == 1 else 2, h**w)
                  for a, w, h in L]
            m = shortest(3, ed, 2, True)
            assert m is not None and m > 1
            # Pair norm gcds exclude any shared prime >n, hence tensor budget is 1.
            print('  actual sign certificate at q=11: T=1, minimum mass', m)
    print('PASS')


if __name__ == '__main__':
    main()
