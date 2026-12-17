"""Exact quadratic norm and parity cuts for the harmonic polynomial.
Requires CPython and python-flint. No floating-point evaluations.
"""
from math import gcd, lcm, prod, isqrt
from flint import fmpz as Z, fmpz_poly as Poly, nmod_poly

def divs(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def act(P, a, d):
    coeffs = [0] * d
    for i, b in enumerate(P):
        coeffs[(a * i) % d] = b
    return Poly(coeffs)


def times(P, Q, d):
    R = P * Q
    return R.truncate(d) + R.right_shift(d)


def orbit_product(P, d, group):
    # Extend the current subgroup by a cyclic quotient and use doubling.
    H = {1}
    for a in sorted(group):
        if a in H:
            continue
        powers = [1]
        while powers[-1] * a % d not in H:
            powers.append(powers[-1] * a % d)
        H = {b * j % d for j in H for b in powers}
        R, j = P, 1
        for bit in bin(len(powers))[3:]:
            R = times(R, act(R, powers[j], d), d)
            j *= 2
            if bit == "1":
                R = times(R, act(P, powers[j], d), d)
                j += 1
        P = R
    assert H == set(group)
    return P


def signed(r):
    return r if r % 4 == 1 else -r


def norm(C, D):
    x, y = C
    return x*x - D*y*y


def mul(C, E, D):
    x, y = C
    z, w = E
    return x*z + D*y*w, x*w + y*z


def relative(A, d, r):
    # Choose sqrt(D) by the same primitive Gauss sum at every d.
    D = signed(r)
    phi = Poly.cyclotomic(d)
    G = Poly([Z(j).jacobi(r) for j in range(r)]).inflate(d // r) % phi
    assert (G * G - D) % phi == 0
    H = [a for a in range(1, d) if gcd(a, d) == 1 and Z(a).jacobi(r) == 1]
    assert 2 * len(H) == phi.degree()
    C = orbit_product(A, d, H) % phi
    j = G.degree()
    y, rem = divmod(C[j], G[j])
    x = C[0] - y * G[0]
    assert not rem and C == G * y + x
    assert x % 2 and not y % 2
    return x, y


def packets(m):
    n = m * m
    M = 1 << (n.bit_length()-1)
    assert 6*M <= 4*n < 7*M
    L = Z(lcm(*range(1, n+1)))
    h = [L] + [L // i for i in range(1, n+1)]
    ds = divs(n)[1:]
    rs = [r for r in divs(m)[1:] if all(r % (j*j) for j in range(2, r+1))]
    R, C = {}, {}
    for d in ds:
        coeffs = [0] * d
        for i, b in enumerate(h):
            coeffs[(i - M) % d] += b
        A = Poly(coeffs)
        for r in rs:
            if d % r:
                continue
            C[d, r] = relative(A, d, r)
            N = norm(C[d, r], signed(r))
            assert N > 0 and N % 4 == 1
            assert R.setdefault(d, N) == N
        if d <= 150:
            assert Poly.cyclotomic(d).resultant(A) == R[d]
    return R, C


def saturation(t, B):
    # gcd(t,B^k), stopping early at a fixed point.
    g = t.gcd(B)
    while True:
        h = t.gcd(g*g)
        if h == g:
            return g
        g = h


def basis(R):
    # Each row carries the exponents in all the R[d].
    blocks = {}
    def add(b, row):
        if b == 1:
            return
        dest = blocks.setdefault(b, {d: 0 for d in R})
        for d in R:
            dest[d] += row[d]
    for d in R:
        add(R[d], {e: int(e == d) for e in R})
    while True:
        keys = list(blocks)
        split = next(((b,c,g) for i,b in enumerate(keys) for c in keys[i+1:]
                      if (g := b.gcd(c)) != 1), None)
        if not split:
            break
        b,c,g = split
        row, col = blocks.pop(b), blocks.pop(c)
        add(b//g, row)
        add(c//g, col)
        add(g, {d: row[d]+col[d] for d in R})
    assert all(R[d] == prod(b**row[d] for b,row in blocks.items()) for d in R)
    return blocks


def allocation(R):
    E = {d: Z(1) for d in R}
    B = E.copy()
    U = E.copy()
    W = prod(R.values())
    mult = E.copy()
    C = Z(1)
    for b,row in basis(R).items():
        s = sum(row.values())
        owner = min(d for d in R if row[d]%2) if s%2 else None
        C *= b**(s//2)
        for d in R:
            if d == owner:
                E[d] *= b
            else:
                B[d] *= b
            mult[d] *= b**((s-row[d])//2)
            if (s-row[d])%2:
                U[d] *= b
    assert W == C*C*prod(E.values())
    for d in R:
        assert B[d] % U[d] == 0 and E[d].gcd(B[d]) == 1
        assert W == R[d] * mult[d]**2 * U[d]
        assert all(B[d] % E[e] == 0 for e in R if e != d)
    return E, B


def masks(m, R, C):
    E, B = allocation(R)
    L = Z(lcm(*range(1, m*m+1)))
    for d in R:
        r = max(r for e,r in C if d == e)
        D = signed(r)
        X,Y = C[d,r]
        c = X.gcd(Y)
        x,y = X//c, Y//c
        t = x*x-D*y*y
        g = saturation(t, B[d]*L)
        assert t*c*c == R[d] and t%4 == 1 and x.gcd(y) == 1
        assert (t//g).gcd(B[d]*L) == 1
        assert E[d].gcd(t//g) != 1
        yield d,D,x,y,t,g


def sign(mask,v):
    d,D,x,y,t,g = mask
    a = abs(x+v*y)
    b = Z(v*v-D)
    # Periodicity in the odd denominator.
    return b.jacobi(a % (4*abs(b))) * (a % g).jacobi(g)


def local(m, p, expected):
    n = m*m
    assert n % p and n % 2 and all(p % i for i in range(2, isqrt(p)+1))
    M = 1 << (n.bit_length()-1)
    assert 6*M < 4*n < 7*M
    e = 0
    while p**(e+1) <= n:
        e += 1
    j, k = n//p**e, n//p**(e-1)
    assert e >= 2 and k == j*p
    X = nmod_poly([0,1], p)
    H = nmod_poly([0]+[pow(i,-1,p) for i in range(1,j+1)], p)
    G = (X.pow_mod(n,H)-1).gcd(H)
    assert G.degree() == len(expected)
    for a,d,w in expected:
        assert G(a) == 0 and a != 1
        assert next(i for i in range(1,p) if pow(a,i,p) == 1) == d
        z = pow(a,p,p*p)
        assert pow(z,d,p*p) == 1
        value = sum((p if i%p else 1) * pow(z,i,p*p)
                    * pow(i if i%p else i//p,-1,p*p)
                    for i in range(1,k+1))
        assert value % (p*p) == p*w and 0 < w < p
    print("local", m, p, e, j, expected)
    return {d:Z(p) for _,d,_ in expected}


def overlap():
    # Actual local factors only, not the full integer resultants.
    m = 260630742889935
    R = local(m,19,[(7,3,18),(17,9,15)])
    R.update(local(m,331,[(329,15,12),(126,55,173),(272,165,129)]))
    E,B = allocation(R)
    assert E[15] == 331 and prod(E.values()) == 331
    assert all(b%19 == 0 for b in B.values()) and B[15]%331 != 0
    # A separate arithmetic stress test with varying common depths.
    P = (3,5,7,11,13)
    rows = [(1,1,0), (1,1,1), (3,1,1), (3,1,2), (0,2,7)]
    R = {d:Z(prod(p**row[d] for p,row in zip(P,rows))) for d in range(3)}
    E,B = allocation(R)
    for p,row in zip(P,rows):
        owners = [d for d in R if B[d]%p and row[d]%2]
        assert len(owners) == sum(row)%2


def main():
    overlap()
    for m,v in [(5,4),(7,8),(21,104),(29,1)]:
        R,C = packets(m)
        probes = list(masks(m,R,C))
        assert all(not any(R[d].gcd(R[e]) != 1 for e in R if d<e) for d in R)
        assert all(not all(sign(q,w) == -1 for q in probes) for w in range(v))
        for q in probes:
            d,D,x,y,t,g = q
            assert sign(q,v) == abs(x+v*y).jacobi(t//g) == -1
        print("all negative above degree", m, v, [(q[0],int(q[5])) for q in probes])


if __name__ == "__main__":
    main()
