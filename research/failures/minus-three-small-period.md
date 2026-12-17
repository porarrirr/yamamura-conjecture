# The inverse shift −3 cannot use the three smallest 2-parts

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The proposed sufficient condition was to obtain a negative second-band
symbol at an odd prime p ≥ 5 by requiring the odd part v of p−1 to
divide m²+3, with m odd, 3 ∤ m and p−1 equal to 2v, 4v or 8v.

No such prime can work. Each prime q dividing v gives a nontrivial
cube root of unity modulo q, so v ≡ 1 (mod 3). For 2v and 8v this
forces 3 ∣ p. For 4v the sign is that of 27/8, a square since both
2 and 3 are nonsquares. Prime powers in v do not change the obstruction.
See [no_smaller_two_part](../../Yamamura/Research/RoughSplitPeriod.lean).
For 16v, the example p = 6449, m = 58816621 in the same file works.
The obstruction concerns this specific congruence and this same p.

Run `lake build Yamamura.Research.RoughSplitPeriod` and
`python3 Yamamura/Research/check_rough_split_periods.py`.
See [the argument and exact coverage](../strategies/rough-split-periods.md).
