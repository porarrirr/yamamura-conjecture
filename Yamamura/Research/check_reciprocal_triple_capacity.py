"""Exact reciprocal completion, trace/multiplicity, and inert angular controls."""
from math import comb, lcm
from flint import fmpq, fmpq_poly, fmpz_poly, nmod_poly
from sympy import primerange


def chi(a, p):
    r = pow(int(a) % p, (p - 1) // 2, p)
    return r if r != p - 1 else -1


def rev(poly, n, p):
    return nmod_poly([int(poly[n - j]) for j in range(n + 1)], p)


def cs(n, p, c=1):
    return nmod_poly([c] + [pow(j, -1, p) for j in range(1, n + 1)], p)


def test(n, p, c=1):
    F = cs(n, p, c)
    R = rev(F, n, p)
    X = nmod_poly([0, 1], p)
    S = nmod_poly([1] * n, p)
    W = F + X * R
    assert W == rev(W, n + 1, p)
    assert W.derivative() == (n + 1) * R
    assert X * R.derivative() == n * R - S
    D = F.gcd(S)
    A = D.gcd(rev(D, D.degree(), p))
    H = F.gcd(R)
    E = H // A**2
    assert H.gcd(H.derivative()) == A
    assert W.gcd(W.derivative()) == A**2 * E
    assert W.gcd(W.derivative()).gcd(W.derivative().derivative()) == A
    assert (W % (A**3 * E**2)).is_zero()
    assert 3 * A.degree() + 2 * E.degree() <= W.degree() <= n + 1
    # Inversion-invariant singular set, allowing pairs of distinct factors.
    _, fac = A.factor()
    selfrec = sum(u * int(u[0]) == rev(u, u.degree(), p) for u, _ in fac)
    assert chi(A(1), p) == (-1)**selfrec * chi(-1, p)**(A.degree() // 2)
    # Near-degree completion: compare the short trace as well as its repeated roots.
    g = p - n
    if g <= n + 1:
        short = cs(g - 1, p)
        Rshort = rev(short, g - 1, p)
        J = short + X * Rshort
        if c == 1:
            assert ((J - (F + X**g * R)) % S).is_zero()
            assert (J % A).is_zero()
            K = A.gcd(short)
            K3 = K.gcd(X**(g - 1) - 1)
            assert (J % (A * K * K3)).is_zero()
            assert A.degree() + K.degree() + K3.degree() <= g
    return A, E


def unit(n, p, c):
    den = lcm(*range(1, n + 1))
    S = fmpz_poly([1] * n)
    F = fmpz_poly([c * den] + [den // j for j in range(1, n + 1)])
    res = int(S.resultant(F))
    assert res
    d = 0
    while res % p == 0:
        res //= p
        d += 1
    return d, chi(res * (-1)**((n - 1)//2) * n, p)



def trace_exact(n):
    N = n + 1
    m = N // 2
    X = fmpq_poly([0, 1])
    F = fmpq_poly([1] + [fmpq(1, j) for j in range(1, n + 1)])
    R = fmpq_poly([F[n-j] for j in range(n+1)])
    W = F + X * R
    C = [fmpq_poly([2]), X]
    for j in range(2, m + 1):
        C.append(X*C[-1] - C[-2])
    P = fmpq_poly([W[m]]) + sum(W[m+j]*C[j] for j in range(1, m+1))
    B = fmpq_poly([1]) + sum(C[1:m], fmpq_poly())
    J = m*m*P**2 - (X*X-4)*P.derivative()**2
    assert J.degree() == n
    assert J[n] == fmpq(N*N, n)
    assert J.derivative() == 2*N * P.derivative() * B
    pull = [fmpq(0)] * (2*n+1)
    for j in range(n+1):
        for k in range(j+1):
            pull[n+j-2*k] += J[j]*comb(j, k)
    assert fmpq_poly(pull) == N*N*F*R

    Fdisc = (-1)**(n*(n-1)//2) * F.resultant(F.derivative()) / F[n]
    Jdisc = (-1)**(n*(n-1)//2) * J.resultant(J.derivative()) / J[n]
    # Derivation handles the leading-coefficient power defect deg J = 2m-1.
    PP = P.resultant(P.derivative())
    assert Fdisc != 0 and PP != 0
    expected = fmpq((2*N)**n * m**(2*m-3) * N**(2*(m-1)), N*N)
    assert Jdisc == Fdisc * expected * PP**2
    return P, B, J, PP


def val_integer(a, p):
    assert a
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def main():
    for n in range(3, 102, 2):
        _, _, J, PP = trace_exact(n)
        for p, depth_F, depth_J in {
            21: [(41, 2, 6)], 25: [(41, 0, 2), (73, 0, 2)],
        }.get(n, []):
            DJ = (-1)**(n*(n-1)//2) * J.resultant(J.derivative()) / J[n]
            assert val_integer(int(DJ.numerator), p) == depth_J
            assert unit(n, p, 1) == (depth_F, -1)
            assert val_integer(int(PP.numerator), p) == (depth_J-depth_F)//2
    rows = common = repeats = 0
    controls = {}
    for n in range(3, 84, 2):
        for p in primerange(n + 2, n + 92):
            A, E = test(n, p)
            rows += 1
            common += A.degree() > 0
            repeats += E.degree() > 0
            if A.degree() > 0 and len(controls) < 20:
                controls[n, p] = (A.degree(), E.degree())
    # Same nonsplit root packet, actual plus every shift by one p-adic digit.
    signs = {1: 0, -1: 0}
    for t in range(41):
        A, E = test(21, 41, 1 + 41*t)
        assert A.degree() == 2 and E.is_one()
        dep, sig = unit(21, 41, 1 + 41*t)
        assert dep == 2
        signs[sig] += 1
    assert signs == {1: 20, -1: 21}
    # A nonstationary double root, and a reciprocal split stationary triple pair.
    synthetic = set()
    for n, p in [(3,5), (5,11), (7,29), (9,19), (21,41), (25,31), (31,61)]:
        for c in range(p):
            A, E = test(n, p, c)
            synthetic.add((A.degree(), E.degree()))
    assert any(k > 0 for a, k in synthetic)
    assert any(a > 0 for a, k in synthetic)
    print("50 independent rational trace/discriminant identities; valuation anchors (2→6, 0→2, 0→2)")
    print(f"{rows} actual rows; reciprocal={common}; other repeated={repeats}; anchors={controls}")
    print(f"synthetic multiplicity patterns={sorted(synthetic)}; nonsplit shift signs={signs}; actual={unit(21,41,1)}")


if __name__ == "__main__":
    main()
