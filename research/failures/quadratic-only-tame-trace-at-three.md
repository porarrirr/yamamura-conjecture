# A quadratic-only tame trace lift fails at 3

**Refuted auxiliary claim.** For any odd tame probe \(p\), a single
quadratic correction to an arbitrary trace representative recovers
the normalized reciprocal product through modulus \(p^{a+3}\), where
\(a=\lfloor\log_p n\rfloor\).

Take the strict-Q3 odd square \(n=25\), \(p=3\), and the trace ring
with monic polynomial \(Y^2+Y-1\). With \(a=2\) and representative
\(z=Y+3\), the uncorrected product is \((116,152)\) modulo \(3^5\),
in the basis \(1,Y\). Subtracting the quadratic correction yields
\((197,71)\), while the actual value is \((197,152)\).
The cubic displacement term is divided by \(3\) and survives at the
claimed precision. Subtracting it gives the correct result.

The basic precision \(p^{a+2}\), including the extra product precision
for a genuinely double reciprocal collision, is unaffected. The
quadratic-only rule through \(p^{a+3}\) works for \(p\ge5\).
See [the exact derivation](../strategies/tame-trace-curvature.md).
Replay `python3 Yamamura/Research/check_tame_trace_curvature.py`.
