"""Independent controls for the arbitrary-leading-band compression (Python/SymPy)."""

from math import lcm
from time import perf_counter
import warnings

from sympy import Poly, primerange, symbols
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)
X = symbols("x")


def small_powers(n, H):
    """Return (X^n, 1+...+X^(n-1)) modulo H by a left-to-right binary fold."""
    a = Poly(1, X, domain=H.domain).rem(H)
    s = Poly(0, X, domain=H.domain)
    x = Poly(X, X, domain=H.domain)
    for bit in bin(n)[2:]:
        s = (s + a * s).rem(H)
        a = (a * a).rem(H)
        if bit == "1":
            s = (s + a).rem(H)
            a = (a * x).rem(H)
    return a, s


def band_poly(p, m):
    return Poly.from_dict(
        {(j - 1,): m * pow(j, -1, p) % p for j in range(1, m + 1)},
        X,
        modulus=p,
    )


def aux_norm(n, H):
    a, s = small_powers(n, H)
    # Independent one-shot monic remainder (linear in n here).
    G = Poly.from_list([1] * n, X, domain=H.domain)
    assert a == Poly(X**n, X, domain=H.domain).rem(H)
    assert s == G.rem(H)
    # Lean uses a 0×0 determinant at band one, even when the remainder is zero.
    # SymPy's ordinary resultant uses a different convention for (1, 0).
    raw = 1 if H.degree() == 0 else H.resultant(s)
    assert int(raw) % H.domain.mod == int(H.resultant(G)) % H.domain.mod
    return int(raw) % H.domain.mod


def full_controls():
    counts = {"compared": 0, "repeated": 0, "zero": 0, "higher": 0}
    for n in range(3, 102, 2):
        L = lcm(*range(1, n + 1))
        ds = [L // k for k in range(n, 0, -1)] + [L]
        for p in primerange(2, min(n + 1, 32)):
            q = int(p)
            while q * p <= n:
                q *= p
            m = n // q
            H = band_poly(p, m)
            u = L // q % p
            c = u * pow(m, -1, p) % p
            assert c != 0
            F = Poly.from_list(ds, X, modulus=p)
            G = Poly.from_list([1] * n, X, modulus=p)
            R = int(F.resultant(G)) % p
            r = aux_norm(n, H)
            assert R == pow(c, n - 1, p) * r % p, (n, p, q, m, R, r)
            counts["compared"] += 1
            counts["repeated"] += H.gcd(H.diff()).degree() > 0
            counts["zero"] += r == 0
            counts["higher"] += m >= 4
    assert min(counts.values()) > 0
    print(counts)


def large_control():
    p, e, m = 7, 60, 4
    n = (15 * 7**29 + 6) ** 2
    assert 4 * p**e <= n < 5 * p**e and n % 4 == 1 and n % p == 1
    assert 3 * 2**169 <= n < 7 * 2**168  # difficult dyadic quarter
    H = band_poly(p, m)
    a, s = small_powers(n, H)
    assert H == Poly((X - 3) * (X + 1) ** 2, X, modulus=p)
    assert s.eval(3) % p == 6 and s.eval(-1) % p == 1
    assert int(H.resultant(s)) % p == 6
    print(f"n={n}; p={p}, e={e}, m={m}; small norm=6; remainder={s.as_expr()}")


if __name__ == "__main__":
    start = perf_counter()
    full_controls()
    large_control()
    print(f"{perf_counter() - start:.2f}s")
