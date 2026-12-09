from fractions import Fraction
import argparse


def split5(n):
    assert n != 0
    a = 0
    while n % 5 == 0:
        a += 1
        n //= 5
    return a, n


def valuation(h):
    return split5(h.numerator)[0] - split5(h.denominator)[0]


def tree_check():
    todo = list(range(1, 5))
    positive = {}
    checked = []
    while todo:
        k = todo.pop(0)
        h = sum((Fraction(1, i) for i in range(1, k + 1)), Fraction(0))
        v = valuation(h)
        checked.append((k, v))
        if v > 0:
            positive[k] = v
            todo.extend(range(5*k, 5*k+5))
    assert positive == {4: 2, 20: 1, 24: 1}
    assert len(checked) == 19
    return checked


def squareclass(n):
    assert n >= 5 and n % 4 == 1
    a, d = split5(n)
    q, e = 1, 0
    while q*5 <= n:
        q *= 5
        e += 1
    m = n//q
    t = 0
    if a and m == 4:
        prefix = d//(5**(e-a-1))
        t = 2 if prefix in (20, 24) else 1
        assert e-a >= t
    v = a-e*(n-1)+(5**a-1)*t
    u = (d if m < 4 else d*d*(4 if d % 3 == 0 else 1)) % 5
    return v, u


def ramified_check():
    import sympy as s
    x = s.symbols('x')
    count = 0
    for a in (1, 2):
        for d in (1, 9, 13, 17, 21, 101, 121):
            n = 5**a*d
            q = 1
            while 5*q <= n:
                q *= 5
            z = 5**a
            e = split5(q)[0]
            v,_ = squareclass(n)
            w = v-a+e*(n-1)
            mod = 5**(w+1)
            c = [0]*z
            c[0] = q % mod
            for k in range(1,n+1):
                b, k0 = split5(k)
                c[k%z] = (c[k%z] + 5**(e-b)*pow(k0,-1,mod)) % mod
            A = sum(c[i]*x**i for i in range(z))
            G = sum(x**i for i in range(z))
            R = int(s.resultant(G,A,x)) % mod
            assert R == 5**w, (a,d,R,w)
            count += 1
    return count


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--check', type=int, default=101)
    p.add_argument('--limit', type=int, default=10001)
    args = p.parse_args()
    print('harmonic tree:', tree_check())
    import sympy as s
    x = s.symbols('x')
    count = 0
    for n in range(5, args.check+1, 4):
        D = s.discriminant(1+sum(x**k/s.Integer(k) for k in range(1,n+1)),x)
        an, un = split5(int(s.numer(D)))
        ad, ud = split5(int(s.denom(D)))
        assert (an-ad, un*pow(ud,-1,5)%5) == squareclass(n), n
        count += 1
    print('exact rational discriminants:', count)
    print('ramified resultant congruences:', ramified_check())
    count = singular = squares = witnesses = 0
    from math import isqrt
    for n in range(5, args.limit+1, 4):
        v,u = squareclass(n)
        a,d = split5(n)
        witness = v%2 != 0 or u in (2,3)
        assert v%2 == a%2
        if isqrt(n)**2 == n:
            squares += 1
            assert not witness
        if a:
            q=1
            while 5*q <= n: q*=5
            if n//q == 4 and witness: singular += 1
        witnesses += witness
        count += 1
    print('formula enumeration:', count, 'witnesses:', witnesses,
          'singular witnesses:', singular, 'square degrees (all local squares):', squares)


if __name__ == '__main__':
    main()
