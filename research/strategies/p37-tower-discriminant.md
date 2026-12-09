# A kernel-checked 37-adic witness for the whole square tower

Scope: #1, comment 7545143103; formalization of the split
example proposed in #293 from the root-value tools in #309.
The worktree is based on the verified #309 revision
142a04cc02f0d04c9e765c0a9e43d7f7ddad9266, which descends from
current main. This is not a new active route or a complete proof
of Yamamura’s conjecture.

## Lean endpoints

- **P37TowerDiscriminant.discriminant_valuation**: for every
  integer $r\ge2$, put $q=37^r$ and $N=9q$. The actual rational
  discriminant of the fixed polynomial $F_N$ has additive
  37-adic valuation $q-r(N-2)$, possibly negative, stated using the
  multiplicative valuation on the p-adic algebraic closure.
- **P37TowerDiscriminant.tower_discr_nonsquare**: for every
  $k\ge1$, the rational discriminant at $N=9\cdot37^{2k}$
  is not a square. Indeed the above exponent is odd, whereas
  the valuation of a nonzero rational square has even exponent.

The first degree in this family is $12321$, inside the hard
dyadic quarter since $12288\le12321<14336$. The whole family is
not contained in that quarter, but it meets the quarter infinitely often:
the fractional parts of $\log_2(9)+2k\log_2(37)$ are dense
because $\log_2(37)$ is irrational. This rotation observation is
not needed by the formal discriminant theorem.

## Arithmetic and root product

Hensel's lemma lifts each of the following representatives from
$\mathbb{Z}/37^2\mathbb{Z}$ to a distinct ninth root in
$\mathbb{Z}_{37}$, preserving the indicated precision.
Write $B_N=37^rF_N$.

| Root modulo 37 | Lift modulo 1369 | Actual $B_N$ scalar value modulo 1369 |
|---|---:|---:|
| 1 | 1 | 589 |
| 7 | 932 | 1005 |
| 9 | 1045 | 146 |
| 10 | 787 | 11 |
| 12 | 678 | 178 |
| 16 | 1015 | 879 |
| 26 | 581 | 999 |
| 33 | 1069 | 687 |
| 34 | 737 | 983 |

These are kernel-checked uniformly in $r\ge2$, not by evaluating
finitely many tower degrees. The normalized harmonic recursion
separates multiples of 37 at each depth. Since a ninth root satisfies
$w^{37}=w$, modulo $37^2$ all layers but the seed and the first
unit layer vanish. The first unit layer is zero modulo 37 by
an exact quotient-remainder sum and the finite seed table.
Only the row 26 has valuation 1, since $999=37\cdot27$.

The full critical product uses every pair $(w,\eta)$, where $w$
is a lifted ninth root and $\eta$ a $q$th root, with the point 1
removed. Raising to the $q$th power recovers $w$, so the pairs
are distinct; the root-count argument also proves exhaustivity.
At a nonidentity ninth-root fiber the #309 theorem makes the
variation from the scalar at least two levels deeper in valuation.
For the identity fiber the scaled denominator-layer sum shows every
difference from $B_N(1)$ has valuation at least 1. Thus
exactly $q$ critical factors, all in row 26, have valuation 1.
The normalized critical resultant has valuation $q$.
The discriminant identity adds $r$ for the factor $N$ and subtracts
$r(N-1)$ for the denominator.

## Paper-level unit refinement (not used in Lean)

After dividing by its exact power of 37, the normalized critical
product has residue 11. Each nonidentity fiber has the same
normalized residue as its base scalar, raised to $q$; their
combined product is
$6\cdot35\cdot11\cdot30\cdot28\cdot27\cdot21\cdot21=11\bmod37$.
The pure-root unit contribution is $34^{q-1}=1\bmod37$.
The discriminant's sign is positive in the resultant formula since
$N\equiv1\bmod4$, and its normalized factor $N/37^r$ is 9.
Consequently the normalized discriminant unit is $11\cdot9=25\bmod37$.
Thus for $r\ge2$ the prime 37 witnesses non-squareness precisely
when $r$ is even. The unit assertion and the odd-$r$ local-square
converse in this paragraph remain paper calculations.

## Reproduction and scope

Use Lean and Mathlib 4.36.0. Run:
~~~sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/generate_status.py --check
python3 scripts/verify.py --report .lake/p37-tower-final.json
~~~

The fixed target, proof graph and workflow are unchanged.
A witness for a prescribed arbitrary hard-quarter odd square
remains the unresolved global obligation.
