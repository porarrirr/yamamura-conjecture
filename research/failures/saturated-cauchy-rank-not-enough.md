# Rank deficiency can survive at the extreme clipped digit

Ref [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1) and [the saturated-row strategy](../strategies/near-square-cauchy-cut.md). Distinguish the linear rank test from geometric pole consistency.

**Rejected shortcut:** for every odd relative length \(t\), the actual \(t\times t\) clipped matrix at leading digit \(b=t^2-1\) has full rank at every \(p>b\).

Take \(t=19,b=360,p=503\). The long rows have rank 18 and the short row does not increase it. The actual normalized kernel starts \(1,484,15\); \(484^2\not\equiv15\bmod503\), so it is not geometric. A direct kernel witness and RREF give the exact rank. Equivalently \(503\) divides \(\binom{360}{18}-1\), the necessary and sufficient linear rank-deficiency condition from evaluating the extended numerator at the short row.

The configuration occurs at the strict-Q3 degree \(56146029386543386029565058676144325099^2\), leading depth 27 and \(b=360\). The primitive 361st roots have residue degree 171 and their 19th powers have degree 9. This is not a false positive for odd support alone; it is a false positive for linear rank as a complete exclusion test. The separate \(t=127\) split-base control in the strategy tests the unbounded actual support theorem.

Replay: python3 Yamamura/Research/check_near_square_cauchy_cut.py; python3 scripts/verify.py.
