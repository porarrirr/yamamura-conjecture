# Short reciprocal and rational-trace gates can lose actual support

Refs #1, #657, #675, #677, and [the exact binomial gate](../strategies/inverse-trace-binomial-gate.md).

* The short reflected polynomial for \(g=p-n\) is not a sufficient
  reciprocal singularity test. Actual strict-Q3 \(n=25,p=199\) has
  the short candidate \(X^2+112X+1\bmod199\) of primitive order 25.
  Neither root is singular for the actual \(F_{25}\); the additional
  binomial gate removes the candidate. At \(n=25,p=89\) the corresponding
  false short candidate \(X^2+80X+1\bmod89\) has order 5.
* A midpoint element with zero rational trace need not vanish, even
  for actual harmonic input. For \(n=13,p=31\) in the degree-four
  factor \(X^4+22X^3+27X^2+22X+1\), the symmetric coordinate of
  \(F_n/(1-X^p)\) equals \(1+8X+2X^2+17X^3\), nonzero with zero
  rational trace. Its short residue gate already fails. Thus this is
  not a counterexample to using rational trace *and* the short gate
  together; no claimed joint sufficiency was used.
  
Replay: python3 Yamamura/Research/check_inverse_trace_binomial_gate.py
with Python 3.12.16, FLINT 0.9.0 and SymPy 1.14.0. The small-gcd
same-place test and the two-digit inversion reconstruction remain valid.
