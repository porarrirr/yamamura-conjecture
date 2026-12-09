from math import gcd, isqrt, prod


def factors(n):
    out = {}
    q = 2
    while q*q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q = 3 if q == 2 else q + 2
    if n > 1:
        out[n] = 1
    return out


def order2(p):
    assert factors(p) == {p: 1} and p > 2
    d = p - 1
    for q in factors(d):
        while d % q == 0 and pow(2, d//q, p) == 1:
            d //= q
    assert pow(2, d, p) == 1
    return d


def phi2(m):
    # For odd m, Phi_(2m)(2) = product (1+2^(m/d))^mu(d).
    num, den = 1, 1
    ds = [(1, 1)]
    for p in factors(m):
        ds += [(p*d, -sign) for d, sign in ds]
    for d, sign in ds:
        a = 1 + (1 << (m//d))
        if sign == 1:
            num *= a
        else:
            den *= a
    v, rem = divmod(num, den)
    assert rem == 0
    return v


def selected(s, h):
    assert s > 1 and s % 2 == 1 and h >= 2
    sf = factors(s)
    p = max(sf)
    a = sf[p]
    t = s // p**a
    r = prod(sf)
    if order2(p) != 2*t**h:
        return s**h, 1
    if t == 1:
        assert p == 3
        return s**h, 3
    if h == 2 and s == r:
        return s, 1
    q = next(q for q in sf if q != p and s**h >= q*r*r)
    return s**h//q, 1


def audit_index(s, h, m, remove):
    sf, mf = factors(s), factors(m)
    assert set(sf) == set(mf)
    assert all((mf[q]+h-1)//h == a for q, a in sf.items())
    nonprimitive = [q for q in mf if order2(q) == 2*(m//q**mf[q])]
    assert nonprimitive == ([] if remove == 1 else [remove])
    if m == s and h == 2 and s == prod(sf):
        return
    assert m//prod(mf) >= prod(mf)


def main():
    count = pairs = 0
    for h, bound in [(2, 151), (3, 31), (4, 15), (5, 9)]:
        previous = []
        for s in range(3, bound+1, 2):
            m, remove = selected(s, h)
            audit_index(s, h, m, remove)
            v = phi2(m)
            if m == s and h == 2 and s == prod(factors(s)):
                assert v % 8 == 3
            assert v % remove == 0
            v //= remove
            assert isqrt(v)**2 != v
            c = ((1 << s**h)+1)//3
            assert c % v == 0
            for u in previous:
                assert gcd(v, u) == 1
                pairs += 1
            previous.append(c)
            count += 1
    # Real exceptional orders from earlier PRs; huge values are not constructed.
    examples = [(7, 4363953127297, 1), (21, 3529, 1),
                (9, 135433, 1), (9, 272010961, 1), (9, 135433, 2),
                (3, 19, 2), (3, 19, 1)]
    for t, p, a in examples:
        assert order2(p) == 2*t*t
        s = t*p**a
        m, remove = selected(s, 2)
        audit_index(s, 2, m, remove)
        assert remove == 1 and m != s*s
    # Independent mod-8 product check at the lowest squarefree index.
    mod8 = 0
    for s in range(3, 1002, 2):
        if all(a == 1 for a in factors(s).values()):
            assert phi2(s) % 8 == 3
            mod8 += 1
    transfers = 0
    for h in range(2, 11):
        for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
            if h % p == 0:
                continue
            # A multiple of 4h times the order modulo 4h.
            d = 1
            while pow(p, d, 4*h) != 1:
                d += 1
            k = 4*h*d
            pk = p**k
            assert (pk-1) % (4*h*(p-1)) == 0
            for s in range(3, 16, 2):
                if (h*s-h-1) % p == 0:
                    continue
                x = s + (h+1)*(pk-1)//h
                n = x**h
                assert 2*pk**h <= n < 3*pk**h
                assert n % (p-1) == s**h % (p-1)
                assert n % 4 == s**h % 4
                sign = (-1)**((n-1)//2)
                seed_sign = (-1)**((s**h-1)//2)
                a = sign*n*(pow(2, n, p)+1)*pow(3, -1, p) % p
                b = (seed_sign*pow((h*s-h-1)*pow(h, -1, p), h, p)
                     *(pow(2, s**h, p)+1)*pow(3, -1, p)) % p
                assert a == b
                transfers += 1
    print(f'PASS: {count} exact nonsquares, {pairs} earlier-seed gcds, '
          f'{len(examples)} exceptional index audits, {mod8} mod-8 controls, '
          f'{transfers} exact rational-slope transfers')


if __name__ == '__main__':
    main()
