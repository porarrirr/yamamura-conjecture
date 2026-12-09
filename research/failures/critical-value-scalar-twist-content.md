# Scalar-twist evaluations do not recover actual collision content

Refs #1 (target/exploration), #234/#262, [strategy](../strategies/critical-value-collision-content.md).

Rejected auxiliary claim: for disjoint actual harmonic critical-value blocks S,T and a completely split rational prime p, if p divides every integer specialization of C_ST(U)=prod_{z,w}(G(z)-U G(w)), then p divides its coefficient content (equivalently both block norms).

Exact counterexample: n=441, p=883, S={441}, T={49}, w=-2 mod 883 of order 441. Horner evaluation of the actual normalized harmonic polynomial G=L F_n at all 440 nonidentity powers gives one zero, at exponent 404 in conductor 441 (#234), and no zeros in conductor 49. The set of ratios of the conductor-441 values to conductor-49 values is all of F_883. Thus C_ST(u)=0 mod 883 for every integer u, while the leading coefficient is a unit, so p does not divide the content. This is a false collision at every scalar twist, not a local square or a refutation of Yamamura. The polynomial has degree 10584; its nonzero reduction is divisible by U^883-U.

Replay: python3 Yamamura/Research/check_critical_value_collision_content.py. Standalone exact local Python 3.13.5 / SymPy 1.14.0 PASS; fresh checkout, Lean, cache, repository tests and verifier NOT RUN.

Use the coefficient polynomial, not just integer specializations, for exact collision content. Integer evaluations remain sound one-sided certificates; the fixed-divisor bound is content | fixed divisor | degree! * content. A pointwise universal noncancellation proof remains open.
