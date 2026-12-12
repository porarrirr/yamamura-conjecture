# Complete collision screening by an inverse lift at 2

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7639702207)), #693, #695–#697. Exploration; fixed constant one. No proof-graph or endpoint changes.

## Exact construction

Let \(n>1\) be an odd square, \(L=\operatorname{lcm}(1,\ldots,n)\), \(A=L F_n\),
and \(G=(X^n-1)/(X-1)\). Set \(D(T)=\operatorname{Res}_X(G,A+T)\),
\(W=D(0)\), \(J=D'(0)\). As in #697, the odd prime divisors of
\(\gcd(W,J)\) are exactly the full collision support, not the support
within any finite prime search. Both forms in #693 have this same support.

One can recover the exact \(J\) without rational polynomial inversion,
a characteristic polynomial, or integer factorization. All lifting
occurs in \(R=\mathbb Z[X]/(X^n-1)\), where multiplication is circular
convolution. If \(M\) is the largest dyadic power at most \(n\), then
\(A\equiv X^M\pmod2\): the only index with maximal dyadic denominator
is \(M\). Start with \(B=X^{n-M}\). For \(AB=1\bmod 2^k\), let
\(E=1-AB\) and \(B'=B+BE\); the new error is \(E^2\). This doubles
precision, or the last step may use any smaller target precision.

For any cyclic representative \(B=\sum_{i=0}^{n-1}b_iX^i\), its trace
on the critical algebra \(\mathbb Q[X]/G\) is \(n b_0-B(1)\).
Indeed the full sum over \(n\)-th roots is \(n b_0\) and the omitted
root is 1. Since the inverse exists mod 2, \(W\) is odd and Jacobi's
determinant identity gives \(J\equiv W(n b_0-B(1))\bmod 2^k\)
from a lifted inverse \(B\). The last iteration need not compute all
of \(B'\): its constant coefficient is
\(b_0+\sum_{i=0}^{n-1} b_{-i\bmod n} E_i\) and
\(B'(1)=B(1)(1+E(1))\).

The integer \(J\) is uniquely determined in a known centered interval.
For \(z^n=1\), \(|A(z)|\le L(1+\sum_{j=1}^n1/j)
\le L(1+\operatorname{bitlength}(n))=:H\); each complete or partial
dyadic interval in the harmonic sum contributes at most one.
Differentiating the product for \(D(T)\) gives
\(|J|\le(n-1)H^{n-2}\). It suffices to reach \(2^k>2(n-1)H^{n-2}\).
Lean checks the Newton error and the centered uniqueness step;
the link to the harmonic pencil and the bound are written above.

## At the real polynomial, not at a shifted one

At the strict-Q3 prime-square degree \(29^2=841\), the **entire odd collision
set is empty**: \(W\) has 1,021,701 bits and \(\gcd(W,J)=1\).
Thus the two collision products are \((+1,+1)\), not the
\((-1,+1)\) required for the simultaneous condition. Independently,
the collision-free part of \(W\) is nonsquare by exact integer square root.
The result uses the actual coefficients and excludes all above-degree
and nonsplit collision primes at once. It is a new complete collision
audit at this degree, not new finite coverage of discriminant nonsquareness.

A ramified control distinguishes the roles of the two tests. At the
actual (non-strict-Q3) odd square \(225\) the collision content is
\(3^7\), so the only collision prime is 3. Its discriminant is a
\(\mathbb Q_3\)-square: valuation 8 and unit 1 mod 3. Nevertheless the
two Hasse signs are \((+1,+1)\). This is not an application of the
strict-Q3 sign requirement outside its hypotheses; it tests that
collision-local squareness does not determine the Hasse pair.
The local elimination uses the original integral Hankel matrices, swapping
a diagonal unit into place (creating one with \(e_i+e_j\) if necessary),
or dividing a wholly \(p\)-divisible remaining block by \(p\).

Replay with Python 3.12.16 and python-flint 0.9.0:

    python3 Yamamura/Research/check_dyadic_collision_lift.py
    python3 scripts/verify.py

The default replay includes four independent full characteristic pencil
comparisons at \(9,25,49,81\), two explicit local square-class/Hasse
controls, the complete \(21^2\) check from #696, and the \(29^2\) check.
The argument does not force this gcd to be 1 generally. The first
unresolved mathematical goal is a restriction on collision-local unit
classes and the two Hasse products at arbitrary fixed-constant-one
strict-Q3 degrees with nonempty support.
