"""Check both complete local tables using only Python integer arithmetic."""
from math import isqrt, lcm

# (leading digit, odd extension degree, (root, order, multiplicity,
#      normalized second coefficient at digit 0, zero digits))
TABLES = {
    331: (13, 9, [(329, 15, 1, 12, []),
                  (126, 55, 1, 173, [120]),
                  (272, 165, 1, 129, [255, 322])]),
    439: (144, 387, [(267, 3, 2, 142, [291]),
                     (415, 73, 1, 40, []),
                     (246, 219, 1, 394, [])]),
}


def divide_root(f, a, p):
    """Synthetic division of a monic polynomial in ascending degree."""
    g = f.copy()
    for i in range(len(g)-1, 0, -1):
        g[i-1] = (g[i-1] + a*g[i]) % p
    assert g[0] == 0
    return g[1:]


def xpow_mod(e, f, p):
    """X^e modulo monic f over F_p, by left-to-right binary powering."""
    d = len(f)-1
    assert d > 0 and f[-1] == 1
    v = [1]
    for bit in bin(e)[2:]:
        w = [0]*(2*len(v)-1)
        for i, c in enumerate(v):
            for k, a in enumerate(v):
                w[i+k] += c*a
        if bit == "1":
            w.insert(0, 0)
        while len(w) > d:
            c = w.pop() % p
            i = len(w)-d
            for k in range(d):
                w[i+k] -= c*f[k]
        v = [a % p for a in w]
    return v


def next_digits(p, j, a):
    lift = pow(a, p, p*p)
    assert pow(lift, p-1, p*p) == 1
    h = sum(pow(lift, i, p*p)*pow(i, -1, p*p) for i in range(1, j+1)) % (p*p)
    assert h % p == 0
    s = h//p + sum(pow(a, i, p)*pow(i, -1, p) for i in range(1, j*p) if i % p)
    base = s % p
    # Independently sum the complete blocks as a geometric progression.
    block = sum(pow(a, k, p)*pow(k, -1, p) for k in range(1, p))
    assert base == (h//p + block*sum(pow(a, k, p) for k in range(j))) % p
    bad = []
    for digit in range(p):
        if digit:
            s += pow(a, j*p+digit, p)*pow(digit, -1, p)
        if s % p == 0:
            bad.append(digit)
    return base, bad


def check_table(p, j, r, rows):
    assert all(p % t for t in range(2, isqrt(p)+1))
    f = [j*pow(i, -1, p) % p for i in range(1, j+1)]
    a, b, c = [row[1] for row in rows]
    assert lcm(a, b) == c and len({a, b, c}) == 3
    for z, d, multiplicity, base, bad in rows:
        assert d > 1 and d % 2 and next(k for k in range(1, p) if pow(z, k, p) == 1) == d
        assert all(d % (l*l) for l in range(2, isqrt(d)+1))
        for _ in range(multiplicity):
            f = divide_root(f, z, p)
        assert next_digits(p, j, z) == (base, bad)
        print(p, "root/order/multiplicity/base/exceptions", z, d, multiplicity, base, bad)
    # An odd-order zero cannot have any power equal to -1.
    assert xpow_mod((p**r-1)//2, f, p) == [p-1]+[0]*(len(f)-2)
    print(p, "remaining degree", len(f)-1, "even-order certificate passed", flush=True)


def detected(n, r, e):
    return 2*r**e <= n < 3*r**e and pow(3*(pow(2, n, r)+1), (r-1)//2, r) == r-1


def check_single_rows():
    for p, j, z, d, multiplicity, base, exceptions in [
            (13, 3, 9, 3, 2, 3, [5]), (11, 2, 9, 5, 1, 0, [0, 2, 9])]:
        f = [j*pow(i, -1, p) % p for i in range(1, j+1)]
        for _ in range(multiplicity):
            f = divide_root(f, z, p)
        assert f == [1]
        assert next(i for i in range(1, p) if pow(z, i, p) == 1) == d
        assert next_digits(p, j, z) == (base, exceptions)
        print("single row", p, j, z, d, base, exceptions)


def check_tower():
    s = 396825
    assert s % 330 == 165 and s % 331
    assert 131*331**4 < 10*s*s < 132*331**4
    assert divmod(s*s//331**3, 331) == (13, 39)
    n = (s*331**25)**2
    assert 6*2**455 < 4*n < 7*2**455
    for r in range(5, 192):
        if any(r % t == 0 for t in range(2, isqrt(r)+1)):
            continue
        e = 1
        while r**(e+1) <= n:
            e += 1
        assert detected(n, r, e) == (r == 191)
    assert detected(n, 191, 60)
    print("tower exponent 25, first detector 191^60")


def check_seed():
    base, k = 12045, 1521
    n = base**(2*k)
    assert base == 3*5*11*73 and detected(n, 61, 6953)
    m2 = 2**41237
    assert 6*m2 < 4*n < 7*m2
    for p, e, digit in [(331, 4926, 282), (439, 4697, 12)]:
        j, _, rows = TABLES[p]
        assert n % p and (j*p+digit)*p**(e-1) < n < (j*p+digit+1)*p**(e-1)
        assert all(n % d == 0 and digit not in bad for _, d, _, _, bad in rows)
        print("seed", p, e, j, digit, "all three active")


if __name__ == "__main__":
    for prime, args in TABLES.items():
        check_table(prime, *args)
    check_seed()
    check_tower()
    check_single_rows()
