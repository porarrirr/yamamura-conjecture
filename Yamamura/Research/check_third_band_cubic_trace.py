"""Exact controls for the third-band shifts. Python 3.12, standard library."""
from math import isqrt, lcm


def prime(p):
    return p >= 2 and all(p % u for u in range(2, isqrt(p)+1))


def trace(n, p):
    # Maintain (U_j, U_{j+1}, 12^j) as j runs through binary prefixes.
    x, y, w = 2, -3, 1
    for bit in bin(n)[2:]:
        u, v, z = (x*x-2*w) % p, (x*y+3*w) % p, (y*y-24*w) % p
        if bit == "0":
            x, y, w = u, v, w*w % p
        else:
            x, y, w = v, z, 12*w*w % p
    return x


def by_quotient(n, p):
    # Independent check in F_p[t]/(t^2+3t+12), keeping the full exponent.
    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c-12*b*d) % p, (a*d+b*c-3*b*d) % p
    u = (1, 0)
    for bit in bin(n)[2:]:
        u = mul(u, u)
        if bit == "1":
            u = mul(u, (0, 1))
    return (2*u[0]-3*u[1]) % p


def symbol(x, p):
    y = pow(x, p//2, p)
    return -1 if y == p-1 else y


def cubic():
    passing = []
    for p in range(17, 5001, 2):
        if p % 3 != 2 or not prime(p):
            continue
        h = (p*p-1)//3
        if trace(h, p) != p-1:
            continue
        ys = {trace(1+h*u, p) for u in (1, 2)}
        assert len(ys) == 2 and all((y*y-3*y-27) % p == 0 for y in ys)
        if any(symbol(11*(8-y), p) != -1 for y in ys):
            continue
        passing.append(p)
        for u in range(12):
            n = 1+h*u
            y = by_quotient(n, p)
            assert y == trace(n, p) and pow(2, n, p) == 2
            assert (y in ys) == (u % 3 != 0)
            assert symbol(11*(pow(6,n,p)+pow(2,n,p)-y), p) == (-1 if u % 3 else 1)
    assert 23 in passing and 347 in passing
    print("cubic primes and shifts:", len(passing), 12*len(passing))
    m = 2568543
    assert m % 3 == 0 and m*m >> ((m*m).bit_length()-3) == 6
    assert (m*m-1) == 176*37485301948 and (m*m-1) % 528 != 0
    for a in range(6):
        n = (m * 23**a)**2
        assert 3*23**(9+2*a) <= n < 4*23**(9+2*a)
        assert symbol(11*(8-by_quotient(n,23)), 23) == -1
    assert 2*11**12 <= m*m < 3*11**12 and symbol(3*(pow(2,m*m,11)+1),11) == -1


# These rows are data to be checked. Their discovery is not an input
# to any proof.
ROWS = {
    5: [73699, 323699, 471299, 543299],
    7: [583981, 616909, 756853, 899051, 1234309, 1757237],
    11: [953237, 1259851, 1648987, 2548501, 2605613,
         4243469, 4790389, 5156051, 6135667, 6292483],
    13: [832493, 1010957, 1072811, 2382899, 2605979, 2918291,
         2986229, 4454501, 4908773, 6454109, 8348261, 12485381],
}


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def ceil_root(x, f):
    lo, hi = 0, 1 << ((x.bit_length()+f-1)//f)
    while hi-lo > 1:
        k = (hi+lo)//2
        if k**f < x:
            lo = k
        else:
            hi = k
    return hi


def packets(ell, primes):
    x = 5 << 7000
    f = (ell-1)//2
    step = lcm(*((p*p-1)//(ell*ell) for p in primes))
    assert step % ell != 0 and step % 24 == 0
    # q need not be prime. Each V_(q^j) still uses divisors of n.
    q0 = 1 + step*(ell*pow(step, -1, ell**2) % (ell**2))
    t = ceil_root(x, f)
    q = t + (q0-t) % (step * ell**2)
    assert q % (ell**2) == 1+ell and q % step == 1
    m = q**f
    n = m*m
    assert x <= m and 1000*m < 1005*x and n >> (n.bit_length()-3) == 6
    rows = []
    for p in primes:
        assert prime(p) and p % 8 in (3,5) and (p+1) % ell**2 == 0
        assert symbol(-39, p) == -1
        power = p
        while power*p <= n:
            power *= p
        assert 3*power <= x*x and (1005*x)**2 < 4*power*1000**2
        h = (p*p-1)//ell
        bits = 0
        for j in range(1, ell):
            d = q**j
            assert (d-1) % h == 0 and (d-1)//ell % ell == j
            assert pow(2, d, p) == 2 and pow(6, d, p) == 6
            y = by_quotient(d, p)
            assert y == trace(1+h*((d-1)//h % ell), p)
            s = symbol(11*(8-y), p)
            assert s
            bits |= (s == -1) << (j-1)
        rows.append(bits)
    assert rank(rows) == ell-1
    print("ell, root digits, columns, rank:", ell, len(str(m)), ell-1, rank(rows))


if __name__ == "__main__":
    cubic()
    for ell, primes in ROWS.items():
        packets(ell, primes)
