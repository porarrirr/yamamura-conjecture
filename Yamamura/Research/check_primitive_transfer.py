"""Exact controls for the primitive transfer barrier, not a ray-class search."""
from math import isqrt, lcm


def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p) + 1))


def rank(columns, p):
    pivots = {}
    for column in columns:
        v = [x % p for x in column]
        for i in range(len(v)):
            if v[i]:
                if i not in pivots:
                    c = pow(v[i], -1, p)
                    pivots[i] = [x * c % p for x in v]
                    break
                v = [(x - v[i] * y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def check(q):
    n, d = q*q, q*q-q
    L = lcm(*range(1, n+1))
    A = [L] + [L//s for s in range(1, n+1)]
    p = next(j for j in range(2*n+1, 200*n, 2*n) if prime(j))
    Z = next(j for j in range(2, p) if pow(j, n, p) == 1 and pow(j, q, p) != 1)
    roots = [pow(Z, j, p) for j in range(1, n) if j % q]
    parents = [pow(Z, q*j, p) for j in range(1, q)]

    def reduce_upper(b):
        t = [0]*n
        for i, c in enumerate(b):
            t[i % n] += c
        return [t[j] - t[d + j % q] for j in range(d)]

    def reduce_lower(b):
        t = [0]*q
        for i, c in enumerate(b):
            t[i % q] += c
        return [c - t[-1] for c in t[:-1]]

    def U(H):
        return reduce_lower([(q-1 + (s if s < q else 0))*c
                             for s, c in enumerate(H)])

    def lift(H):
        b = [L + L//n - H[0]]
        for s in range(1, q):
            assert (s*H[s]-L) % d == 0
            b.append(b[0] + (s*H[s]-L)//d)
        B = H + [0]*(q+1)
        for s in range(n):
            B[s] += b[s % q]
        B[0] -= L//n
        B[n] += L//n
        return B

    def evaluate(b, z):
        v = 0
        for c in reversed(b):
            v = (v*z+c) % p
        return v

    A2 = reduce_upper(A)
    assert lift(A2) == A
    m = 8*q**3
    for r in range(3, n):
        if prime(r) and any(n//2 < r**e <= n for e in range(1, n.bit_length())):
            m = lcm(m, r**2)
    # Perturb all the reduced coefficients, including H_0, nontrivially.
    H = [c + m*d*(s*s+3*s+1) for s, c in enumerate(A2)]
    B = lift(H)
    assert B != A and B[0] == L and B[n] == L//n and reduce_upper(B) == H
    assert all((u-v) % m == 0 for u, v in zip(A, B))
    assert [(q-1)*v for v in reduce_lower(B)] == [
        u + (L if i == 0 else 0) for i, u in enumerate(U(H))]
    # Check independent Fourier-kernel reconstruction over the split field.
    vals = {y: evaluate(B, y) for y in roots}
    for x in parents:
        a = n*L
        for y in roots:
            u = x*pow(y, -1, p) % p
            t = pow(y, q, p)
            a += vals[y]*sum((s-(d+s)*t)*pow(u, s, p) for s in range(q))
        assert (a - n*(q-1)*evaluate(B, x)) % p == 0
    # Show the limitation at 1 by an exact, nonzero discrepancy.
    assert (q-1)*sum(B) != L + (q-1)*sum(H) + sum(s*H[s] for s in range(q))

    # Y=X^2 with X=1+2Z, columns indexed by the real elements Z^j+Z^(-j).
    X = [1, 2]
    Y = [X[0]**2, 2*X[0]*X[1], X[1]**2]
    columns = []
    for j in range(n//2+1):
        b = [0]*n
        for k, c in enumerate(Y):
            b[(k+j) % n] += c
            b[(k-j) % n] += c
        columns.append(U(reduce_upper(b)))
    r = rank(columns, p)
    assert r == q-1
    print(f"q={q} p={p} upper={d} primitive_rows={q-1} rank={r} PASS")


if __name__ == "__main__":
    for q in (5, 7, 11, 13):
        check(q)
