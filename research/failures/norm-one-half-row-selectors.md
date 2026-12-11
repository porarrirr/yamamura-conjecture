# Two failed selectors at the half-row norm-one prime

Refs #1, #657, and the [norm-one logarithm analysis](../strategies/norm-one-log-projection.md).

* **Auxiliary claim:** at \(p=2n-1\), one scalar Fermat-log condition
  \(\lambda(x)=-3\bmod p\) is sufficient for \(F_n(x)=0\bmod p\).
  At the actual strict-Q3 degree \(n=7^2=49\), prime \(p=97\),
  the trace \(x+x^{-1}=16\) of a primitive order-49 root passes
  this scalar test. The separate half-row digits are 9 and 85
  rather than the joint required value \(-3/2=47\bmod97\);
  direct evaluation is nonzero. Two other false positives of
  traces 41 and 60 are included in the replay.
* **Auxiliary claim:** whenever \(n=q^2\) is in strict Q3 and \(2n-1\)
  is prime, that prime witnesses the nonsquare discriminant.
  At \(n=59^2=3481\) the prime \(p=6961\) is a unit place, and the
  full discriminant reduces to \(2349\equiv226^2\bmod6961\).
  The exact two-quotient product and a direct modular resultant
  both give 2349. A unit with that residue is square in
  \(\mathbb Q_{6961}\). This is not a rational-square example.
* **Auxiliary lift:** simply extending the two-digit projected log
  formula by one logarithm term and one reflected-tail harmonic
  sum gives the third digit. At \((n,p)=(3,11)\), the actual trace
  is 886 modulo 1331, whereas that extension gives 644.

Replay: python3 Yamamura/Research/check_norm_one_log_projection.py
(Python 3.12.16, FLINT 0.9.0, SymPy 1.14.0). The two separate leading
conditions are exact; the two-digit projection can still be used
together with an actual degree-dependent prime selection.
