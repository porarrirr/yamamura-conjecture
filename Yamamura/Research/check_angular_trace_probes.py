"""Exact checks for cyclotomic angular probes and ramified Hasse signs."""
from functools import cache
from math import gcd
from sys import argv

from flint import nmod_poly
from sympy import cyclotomic_poly, divisors, factorint, mobius, primerange, symbols, totient

X = symbols("x")


@cache
def phi(d):
    return list(reversed(list(map(int, cyclotomic_poly(d, X, polys=True).all_coeffs()))))


@cache
def ram(d, t):
    return sum(e * int(mobius(d // e)) for e in divisors(gcd(d, t)))


def character(u, p):
    v = pow(int(u) % p, (p - 1) // 2, p)
    assert v in (0, 1, p - 1)
    return -1 if v == p - 1 else v


def digit(n, p):
    P, v = 1, 0
    while P * p <= n:
        P *= p
        v += 1
    return n // P, v


def tame(d, p):
    m, k = d, 0
    while m % p == 0:
        m //= p
        k += 1
    return m, k


def leading(n, m, p):
    b, nu = digit(n, p)
    H = nmod_poly([0] + [pow(j, -1, p) for j in range(1, b + 1)], p)
    R = int(nmod_poly(phi(m), p).resultant(H)) if b != 1 else 1
    return R % p, b, nu


def predict_ramified(n, d, p, a):
    m, k = tame(d, p)
    R, b, nu = leading(n, m, p)
    assert k > 0 and R != 0
    if a:
        assert a % d
        return 1 if a % m == 0 else character(R, p)
    if m > 1:
        return character(R * sum(phi(m)), p)
    M = 1 << (n.bit_length() - 1)
    return character(M * R, p) * character(-1, p) ** ((k - nu) % 2)


def mod_gram(n, d, a, p, precision):
    modulus = p**precision
    _, nu = digit(n, p)
    M = 1 << (n.bit_length() - 1)
    r = int(totient(d))
    c = [0] * d
    c[-M % d] = pow(p, nu, modulus) * M % modulus
    for j in range(1, n + 1):
        u = j
        v = 0
        while u % p == 0:
            u //= p
            v += 1
        if nu - v < precision:
            t = (j - M) % d
            c[t] = (c[t] + M * p**(nu - v) * pow(u, -1, modulus)) % modulus
    if a:
        c = [(c[i] - c[(i - a) % d]) % modulus for i in range(d)]
    trace = [ram(d, t) for t in range(d)]
    moments = [sum(v * trace[(i + j) % d] for j, v in enumerate(c) if v) % modulus
               for i in range(2 * r - 1)]
    return [[moments[i + j] for j in range(r)] for i in range(r)]


def gram_hasse(A, p, precision, nu):
    """Independent symmetric elimination at the least valuation; no trace block decomposition."""
    mod = p**precision
    A = [row.copy() for row in A]
    units = []
    valuations = []
    r = len(A)
    for j in range(r):
        # Find a least-valuation matrix entry without precomputing valuations.
        D = 1
        while True:
            hit = next(((i, k) for i in range(j, r) for k in range(i, r) if A[i][k] % (D * p)), None)
            if hit is not None:
                break
            D *= p
            assert D < mod, "increase precision"
        b = next((i for i in range(j, r) if A[i][i] % (D * p)), None)
        if b is None:
            b, k = hit
            for t in range(j, r):
                A[b][t] = (A[b][t] + A[k][t]) % mod
            for t in range(j, r):
                A[t][b] = (A[t][b] + A[t][k]) % mod
        if b != j:
            A[b], A[j] = A[j], A[b]
            for row in A:
                row[b], row[j] = row[j], row[b]
        v, u = 0, A[j][j]
        while u % p == 0:
            u //= p
            v += 1
        assert D == p**v
        units.append(character(u, p))
        valuations.append((v - nu) % 2)
        inv = pow(u, -1, mod // D)
        for i in range(j + 1, r):
            q = (A[i][j] // D) * inv % (mod // D)
            for k in range(i, r):
                A[i][k] = A[k][i] = (A[i][k] - q * A[j][k]) % mod
    odd = sum(valuations)
    value = character(-1, p)**(odd * (odd - 1) // 2)
    for u, v in zip(units, valuations):
        value *= u**((odd - v) % 2)
    return value


def mod8_invariants(A):
    r = len(A)
    sol = [sum((x % 2) << k for k, x in enumerate(row)) + ((row[i] % 2) << r)
           for i, row in enumerate(A)]
    B = [row.copy() for row in A]
    D = 1
    for i in range(r):
        j = next(j for j in range(i, r) if (sol[j] >> i) & 1)
        sol[i], sol[j] = sol[j], sol[i]
        for k in range(r):
            if i != k and (sol[k] >> i) & 1:
                sol[k] ^= sol[i]
        j = next(j for j in range(i, r) if B[j][i] % 2)
        if i != j:
            B[i], B[j] = B[j], B[i]
            D = -D
        D = D * B[i][i] % 8
        u = pow(B[i][i], -1, 8)
        for j in range(i + 1, r):
            v = B[j][i] * u % 8
            for k in range(i + 1, r):
                if v:
                    B[j][k] = (B[j][k] - v * B[i][k]) % 8
    c = [i for i in range(r) if sol[i] >> r]
    C = sum(A[i][j] for i in c for j in c) % 8
    F = int(D in (3, 5))
    E = ((r + 4 * F - C) % 8) // 2
    assert E % 2 == int(D in (3, 7))
    return C, D, (-1)**(E*(E-1)//2)


def controls():
    tests8, tests_odd, mixed, wild, identity = 0, 0, 0, 0, 0
    for n in [25, 49, 441, 1681, 3249, 6561, 13225, 25281]:
        M = 1 << (n.bit_length() - 1)
        assert 6*M < 4*n < 7*M
        for d in divisors(n):
            r = int(totient(d))
            if d == 1 or r > 112:
                continue
            q = int(next(iter(factorint(d)))) if len(factorint(d)) == 1 else 1
            e = int(d % 3 == 0 and mobius(d // 3) != 0)
            expected8 = (4*e, (-1)**(r//2)*5**e % 8, (-1)**((r//2)*(r//2-1)//2))
            tests = sorted({a for a in [1, 2, d-1, *divisors(d)] if 0 < a < d})
            for a in tests:
                # Construct the normalized dyadic weight directly from its six digits.
                c = [0]*d
                for i in range(1, 7):
                    u, v = i, 0
                    while u % 2 == 0:
                        u //= 2
                        v += 1
                    j = (i-4)*(M//4) % d
                    w = 2**(2-v)*pow(u, -1, 8)
                    c[j] = (c[j]+w) % 8
                    c[(j+a)%d] = (c[(j+a)%d]-w) % 8
                tt = [ram(d,k) for k in range(d)]
                t = [sum(w*tt[(j+k)%d] for j,w in enumerate(c) if w)%8 for k in range(2*r-1)]
                A = [[t[i+j] for j in range(r)] for i in range(r)]
                assert mod8_invariants(A) == expected8, (n,d,a,mod8_invariants(A),expected8)
                tests8 += 1
            for p in factorint(d):
                p = int(p)
                m,k = tame(d,p)
                R,b,nu = leading(n,m,p)
                if not R:
                    continue
                for a in [0,*tests]:
                    precision = 2*k + nu + 3
                    A = mod_gram(n,d,a,p,precision)
                    got = gram_hasse(A,p,precision,nu)
                    exp = predict_ramified(n,d,p,a)
                    assert got == exp, (n,d,p,a,got,exp)
                    tests_odd += 1
                    mixed += int(m>1 and a%m!=0)
                    wild += int(m>1 and a!=0 and a%m==0)
                    identity += int(m==1)
    print("actual normalized direct Gram controls", tests8, tests_odd, "mixed/purely wild/identity", mixed,wild,identity,flush=True)


def composite_square_screen(n, d):
    assert len(factorint(d)) > 1 and all(k % 2 == 0 for k in factorint(d).values())
    P, missing, ramified, negative = 1, [], {}, []
    for p in primerange(3, n+1):
        m, k = tame(d,p)
        R, b, nu = leading(n,m,p)
        if not R:
            missing.append(p)
            continue
        c = character(R,p)
        if k:
            ramified[p] = (m,b,R,c, predict_ramified(n,d,p,0))
        elif nu%2 and c < 0:
            P = -P
            negative.append(p)
    return P,missing,ramified,negative


def casework(n,d):
    P,missing,rows,neg = composite_square_screen(n,d)
    assert not missing, (n,d,missing)
    r = int(totient(d))
    real = (-1)**((r//2)*(r//2-1)//2)
    U = real * P
    for _,_,_,_,u in rows.values():
        U *= u
    V={}
    for a in [1,*sorted({m for m,b,R,c,u in rows.values()})]:
        v=P
        for p in rows:
            v*=predict_ramified(n,d,p,a)
        V[a]=v
    print("through-degree primitive",n,d, "unramified",P, "negative count",len(neg),
          "ramified (m,b,R,character,U)",rows, "above",U,V,flush=True)
    return U,V,rows


if __name__=="__main__":
    if "--cases-only" not in argv:
        controls()
    assert casework(3249,3249)[:2] == (-1,{1:-1,9:1,361:-1})
    assert casework(13225,13225)[:2] == (-1,{1:-1,25:-1,529:1})
    assert casework(25281,25281)[:2] == (1,{1:1,9:-1,2809:1})
