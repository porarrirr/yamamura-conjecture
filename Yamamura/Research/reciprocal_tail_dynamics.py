"""Exact replay for reciprocal-tail-dynamics.md. Python 3.13.5, SymPy 1.14.0."""
from functools import lru_cache
import sympy as S


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def rem(a, b, p):
    a = trim(list(a))
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        c = a[-1]*inv % p
        k = len(a)-len(b)
        for i, v in enumerate(b):
            a[k+i] = (a[k+i]-c*v) % p
        trim(a)
    return a


def mul(a, b, p):
    c = [0]*(len(a)+len(b)-1) if a and b else []
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] = (c[i+j]+u*v) % p
    return trim(c)


def powmod(a, k, b, p):
    out = [1]
    while k:
        if k & 1:
            out = rem(mul(out, a, p), b, p)
        a = rem(mul(a, a, p), b, p)
        k //= 2
    return out


def res(a, b, p):
    a, b = trim(list(a)), trim(list(b))
    out = 1
    while len(b) > 1:
        m, n = len(a)-1, len(b)-1
        if m < n:
            if m*n % 2:
                out = -out
            a, b = b, a
            continue
        r = rem(a, b, p)
        if not r:
            return 0
        if m*n % 2:
            out = -out
        out = out*pow(b[-1], m-(len(r)-1), p) % p
        a, b = b, r
    return out*pow(b[0], len(a)-1, p) % p if b else 0


def band_res(p, d):
    b = [pow(j, -1, p) for j in range(1, p-2)]
    q = powmod([0, 1], d, b, p)
    q[0] = (q[0]-1) % p
    q = trim(q)
    if not q:
        return 0
    num = pow(b[-1], d-len(q)+1, p)*res(b, q, p) % p
    den = res(b, [p-1, 1], p)
    return num*pow(den, -1, p) % p


@lru_cache(None)
def order(p, h):
    return int(S.n_order(p, h))


def criterion(p, d):
    eligible = []
    for h in S.divisors(d)[1:]:
        f = order(p, h)
        if f > p-4:
            continue
        if f % 2 or pow(p, f//2, h) != h-1:
            return None
        index = int(S.totient(h))//f
        if h != 3 and p <= 6**index:
            return None
        eligible.append((h, f, index))
    return eligible


def pgcd(a, b, p):
    while b:
        a, b = b, rem(a, b, p)
    return [x*pow(a[-1], -1, p) % p for x in a] if a else []


def main():
    count = nonres = 0
    for p in S.primerange(5, 170):
        for s in range(3, 3002, 2):
            d = s*s
            if d % p == 0:
                continue
            q = 1
            while q*p <= d:
                q *= p
            if d//q != p-3:
                continue
            eligible = criterion(p, d)
            if not eligible:
                continue
            v = band_res(p, d)
            assert v
            count += 1
            nonres += pow(v, (p-1)//2, p) == p-1
    assert (count, nonres) == (44, 23)
    print('criterion pairs and witnesses:', count, nonres)

    x = S.Symbol('x')
    recip = []
    for p in S.primerange(5, 502):
        b = [pow(j, -1, p) for j in range(1, p-2)]
        g = pgcd(b, b[::-1], p)
        if len(g) <= 1:
            continue
        for pol, k in S.factor_list(S.Poly.from_list(g[::-1], x, modulus=p))[1]:
            f = pol.degree()
            if f % 2:
                continue
            a = [int(c) % p for c in pol.all_coeffs()[::-1]]
            if powmod([0, 1], p**(f//2)+1, a, p) != [1]:
                continue
            h = p**f-1
            for r in S.factorint(h):
                while h % r == 0 and powmod([0, 1], h//r, a, p) == [1]:
                    h //= r
            if h % 2 == 0:
                continue
            assert p <= 6**(int(S.totient(h))//f)
            recip.append((p, h, f))
    assert recip == []
    print('odd-order inverse-stable factors:', recip)

    checks = 0
    for p in S.primerange(5, 40):
        for d in range(1, 82, 2):
            if d % p == 0:
                continue
            G = S.Poly(sum(x**j for j in range(d)), x, modulus=p)
            H = S.Poly(sum(pow(j, -1, p)*x**j for j in range(1, p-2)), x, modulus=p)
            assert int(G.resultant(H)) % p == band_res(p, d), (p, d)
            checks += 1
    assert checks == 380
    print('independent direct SymPy resultants:', checks)

    for p, s, expected in [(11,1137,7),(13,535,5),(17,265,10),
                            (47,2151,9),(151,1837,113)]:
        d = s*s
        b = [pow(j, -1, p) for j in range(1, p-2)]
        v = band_res(p, d)
        assert v == expected and criterion(p, d)
        B = S.Poly.from_list(b[::-1], x, modulus=p)
        X = S.Poly(x, x, modulus=p)

        def geom(k):
            if not k:
                return S.Poly(1, x, modulus=p), S.Poly(0, x, modulus=p)
            a, g = geom(k//2)
            g, a = (g*(1+a)).rem(B), (a*a).rem(B)
            if k % 2:
                g, a = (g+a).rem(B), (a*X).rem(B)
            return a, g

        _, g = geom(d)
        assert (pow(b[-1], d-1-g.degree(), p)*int(B.resultant(g))) % p == v
        assert pow(v, (p-1)//2, p) == (1 if p == 47 else p-1)
        print('seed', p, s, d, v, criterion(p, d))


if __name__ == '__main__':
    main()
