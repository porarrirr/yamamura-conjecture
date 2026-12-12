# The two-digit log-only cancellation does not persist one more digit

Refs #1, #677, #679 and [the all-depth projection](../strategies/all-depth-finite-log-projection.md).

**Auxiliary claim tested:** the complete harmonic inversion
projection can be lifted from \(p^2\) to \(p^3\) by retaining its
logarithm term alone, plus one additional reflected-tail sum.

**Actual strict-Q3 obstruction:** \(n=25\), \(p=31\) has stationary
residue roots 2 and 4. The omitted \(p^2\) term in the independently
reconstructed values has digits 8 and 3 respectively. They are
computed directly from the finite trilogarithm in both projections.
The earlier nonsplit test \(n=3,p=11\) also fails: the projected
values 886 and 644 modulo \(11^3\) differ by \(2p^2\).

This does not show that the actual \(n=25\) discriminant are ambiguous, or
that a different projection cannot encode the same correction. It
identifies the surviving term in this projection. Shifted tests
with arbitrarily deep packets are explicitly separate.

Replay: python3 Yamamura/Research/check_all_depth_finite_log_projection.py
(Python 3.12.16, FLINT 0.9.0, SymPy 1.14.0).
