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


def leading_square_fast(n, d, p):
    """For a square of squarefree d0 use Phi_d(X)=Phi_d0(X^d0).
    Reduce it modulo short H before computing the exact resultant."""
    fac = factorint(d)
    assert all(k == 2 for k in fac.values())
    d0 = 1
    for q in fac:
        d0 *= int(q)
    deg = int(totient(d))
    b, nu = digit(n, p)
    if b == 1:
        return 1, b, nu
    H = nmod_poly([0] + [pow(j, -1, p) for j in range(1, b + 1)], p)
    C = nmod_poly(phi(d0),p)
    if b >= deg//2:
        X = nmod_poly([0,1], p)
        return int(C.compose(X**d0).resultant(H)), b, nu
    X = nmod_poly([0,1],p)
    c = int(H[b])
    monic_H = H * pow(c,-1,p)
    remainder = C.compose_mod(X.pow_mod(d0,monic_H),monic_H)
    return (int(H.resultant(remainder))*pow(c,deg-remainder.degree(),p)%p if remainder else 0), b, nu


def primitive_bounded_search(n, limit):
    """Optional bounded split control. A negative scan is not an all-prime result."""
    from sympy import isprime
    C = phi(n)
    tested = 0
    for t in range(2,limit+1,2):
        p = t*n+1
        if not isprime(p):
            continue
        coeff = [1]*(n+1)
        for j in range(2,n+1):
            coeff[j] = -(p//j)*coeff[p%j] % p
        G = nmod_poly(coeff,p).gcd(nmod_poly(C,p))
        assert G.degree()==0,(n,p,G)
        tested += 1
    return tested


def quadratic_norm_controls():
    # Compute the signs of the real norm by exact sine-floor parity.
    # Both exponents are odd, so the choice of half-root prefactors cancels.
    checks = 0
    for q,r in [(3,7),(3,11),(3,19),(3,107),(7,11),(7,19),(11,43)]:
        L = character(q,r)
        for i,j in [(1,1),(1,2),(2,1),(2,2)]:
            A,B = q**i,r**j
            d = A*B
            units = [k for k in range(1,(d+1)//2) if gcd(k,d)==1]
            for a,sign in ((A,-L),(B,L),(q,1 if i>1 else -L),
                            (r,1 if j>1 else L),(A*r,-L if j>1 else 1)):
                if a%d==0:
                    continue
                got = (-1)**(sum((a*k)//d for k in units)%2)
                assert got==sign,(q,r,i,j,a,got,sign)
                checks += 1
    print("independent exact sine-norm sign controls",checks,flush=True)


def composite_square_screen(n, d):
    assert len(factorint(d)) > 1 and all(k % 2 == 0 for k in factorint(d).values())
    P, missing, ramified, negative = 1, [], {}, []
    for p in primerange(3, n+1):
        m, k = tame(d,p)
        R, b, nu = (leading_square_fast(n,d,p) if m==d and d>=103041 else leading(n,m,p))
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

    quadratic_norm_controls()
    U,V,rows=casework(103041,103041)
    assert V[1]*V[9] == -1 and rows[107][2:4] == (63,-1)
    assert character(3,107)==1
    U,V,rows=casework(223729,223729)
    assert V[1]*V[121] == -1 and rows[43][2:4] == (18,-1)
    assert character(11,43)==1
    if "--split-control" in argv:
        assert primitive_bounded_search(25281,5000)==444
        print("25281 primitive split control: 444 empty gcds, 1 <= k <= 5000",flush=True)
