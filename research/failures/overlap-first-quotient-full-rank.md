# Rank-only failure at the first feasible quotient

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), [#619](https://github.com/porarrirr/yamamura-conjecture/pull/619), [#621](https://github.com/porarrirr/yamamura-conjecture/pull/621), and [numerator overlap](../strategies/harmonic-numerator-overlap.md). Target/exploration; this is not a counterexample to Yamamura's conjecture.

The claim “the clipped matrix has full column rank for every interior shape \(t-q+2\le r<q\), \(q<t\), \(p>tq+r\)” is false. At \(t=9,q=8,r=3,p=131,b=75\), the matrix over \(\mathbb F_{131}\) has rank 8 (9 columns). Its kernel is spanned by
\[
 (60,119,107,6,116,31,2,62,1).
\]
The coordinates satisfy the exact nine kernel equations but \(60\cdot107\ne119^2\bmod131\). No nonzero rescaling is a geometric progression. The support is an actual strict-Q3 leading-band shape: \(n=3824042917977^2\), \(K=83\), depth 11 and \(75\cdot131^{11}\le n<76\cdot131^{11}\). The orders of 131 modulo 9 and 81 are 6 and 54, so the relative length over the ninth-power base is 9 at conductor 81.

Replay \(\texttt{python3 Yamamura/Research/check_overlap_harmonic_lanes.py}\) (line printed as “actual rank defect”). The first quotient \(q=t-1\) must use the geometric constraint, not unconditional rank. The narrower conjecture \(t\ge q+2\) is not refuted; the independent \(\texttt{--rank-scan 122}\) ledger verifies a bounded set only.
