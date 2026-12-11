# The relative precision is not a safe paired-reversion cutoff

At odd tame \(p\), an insufficient proposed rule is to truncate
the stationary paired Lagrange sum at index \(k-a\) when asking
for precision \(p^k\) and the derivative contains \(p^a\).
The denominator \(j(j-1)\) can return terms from beyond that
nominal index.

Exact counterexample: the actual strict-Q3 degree \(25\), \(p=3\),
\(a=2\), in the trace quotient \(Y^2+Y-1\) at \(z=Y+3\).
When \(k=10\), the term at index \(9>k-a=8\) is
\((19683,0)\bmod59049\). Dropping it yields
\((55601,58715)\) instead of \((16235,58715)\).
The valuation screen or integral grouped cutoff in
[the reversion strategy](../strategies/tame-trace-reversion.md)
repairs the error. This is a precision obstruction, not a
counterexample to the conjecture.
