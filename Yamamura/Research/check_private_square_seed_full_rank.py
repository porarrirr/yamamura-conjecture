from math import isqrt


def factors(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def exact_order(p, f):
    return pow(2, f, p) == 1 and all(pow(2, f//q, p) != 1 for q in factors(f))


def cyclo(m):
    # Phi_(2m)(2), for m odd, using the Mobius product over rad(m).
    terms = [(1, 1)]
    for q in factors(m):
        terms += [(d*q, -sign) for d, sign in terms]
    a = b = 1
    for d, sign in terms:
        if sign == 1:
            a *= (1 << (m//d)) + 1
        else:
            b *= (1 << (m//d)) + 1
    assert a % b == 0
    return a//b


def nonprimitive(m):
    fs = factors(m)
    if not fs:
        return 1
    p = max(fs)
    f = 2*(m//p**fs[p])
    return p if exact_order(p, f) else 1


def nonsquare(n):
    return isqrt(n)**2 != n


def main():
    low = top = exceptional = 0
    for s in range(3, 1002, 2):
        fs = factors(s)
        if max(fs.values()) != 1:
            continue
        v = cyclo(s)
        assert v % 8 == 3
        p = nonprimitive(s)
        assert v % p == 0
        if p != 1:
            assert v % (p*p) != 0
        if p % 8 != 3:
            assert nonsquare(v//p)
            low += 1
        else:
            assert p % 8 == 3
            w = cyclo(s*s)
            q = nonprimitive(s*s)
            assert q == 1 or s == 3
            assert w % q == 0 and nonsquare(w//q)
            top += 1
        if s > 3 and nonprimitive(s*s) != 1:
            assert nonprimitive(s) == 1
            exceptional += 1
    for t, p in [(21, 3529), (7, 4363953127297)]:
        assert factors(p) == {p: 1}
        assert max(factors(t).values()) == 1 and p > t
        assert exact_order(p, 2*t*t)
        assert not exact_order(p, 2*t)
        # No massive integer construction: mod 8 identity is algebraic.
        assert p % 8 == 1
    print(f'PASS: {low} lowest-index, {top} top-index, {exceptional} small top exceptions; 2 large order controls')


if __name__ == '__main__':
    main()
