# A hard-quarter progression at every large 11-adic scale

This is a special, unbounded family, not a universal prime-selection
result. It uses the same fixed witness prime 11 in two adjacent bands.

Let (n=s^2), where s is odd, is not divisible by 11, and is 2 or 3
modulo 5. Let q=11^e, e≥1. If (2q≤n<4q), the actual rational
discriminant is nonsquare. Here are the small monic resultants in
the exact band bridge:

| Leading band | Monic harmonic part | Small resultant |
| --- | --- | --- |
| 2 | X+2 | 6 |
| 3 | (X−1)(X−3) | 7n |

The nontrivial roots −2 and 3 both have order five. Their geometric
sums are evaluated at exponent n≡4 (mod 5), and the root 1 contributes
n. The exact integer discriminant scale uses n times the residue; hence
the two square classes are 6 and 7 in F_11, both nonsquare. At 11 one
must evaluate at root 1 directly, not divide by the quadratic
denominator 11/2. The known root split is in #174; #72/#203 develop
the broader third-band recurrence and #151 the second-band criterion.

## Every scale, not just infinitely many scales

Let m be the largest power of two at most q, so m≤q<2m. If 10m≤6q,
take L=6m and the hard quarter with dyadic base 4m. Otherwise take
L=max(2q,3m) and base 2m. Direct inequalities give: every integer n
satisfying L≤n≤L+q/20 belongs to (2q≤n<4q) and the indicated hard
quarter. No irrational rotation, prime intervals, or GRH is used.

Set r=floor(sqrt q), x=floor(sqrt L), and s0=110(floor(x/110)+1)+7.
For e≥8, r≥14641. Every s=s0+110j with 0≤j≤floor(r/55000) satisfies
s≡7 (mod 110), x<s and 100s≤100x+r. Since x≤2r+1, this implies
(L≤s^2≤L+q/20). Thus at least floor(sqrt(11^e)/55000)+1 distinct
degrees in one hard quarter are certified **at every e≥8**.
The windows for distinct e are disjoint. For example, at e=8 the
construction gives s=20797, n=432515209, and k=28.

The exact statements are
`BandElevenDyadicScales.discr_nonsquare_two_or_three` and
`BandElevenDyadicScales.hard_odd_square_progression_in_every_scale`
under `Yamamura.Research`. The complementary root congruences
do not supply this nonzero nonresidue: the independent script checks
the exact 110 odd-root/band combinations modulo 110.

## Pins and replay

- #202 `528846c1bbd1ff21fc23293dbce721190171aadb` supplies
  `BandResultantCompression.lean` (blob `531f5d5269297903d7335b185c27612a94176405`)
  and `BandResultantIntegration.lean` (blob `f5f31efe640c6e61ff130d8dc7e9341030d7ae02`).
- #106 `e181c43eeee89d9cefc434091d44575d518e43f6` supplies
  `PAdicBandReduction.lean` (blob `6eccea0f241193eee91dc8e907ffbff6c6d29dfc`).
- #124 `a7ee29cfa3b6bdcb0758b0ff7700d795343253bc` supplies
  `DiscriminantObstructions.lean` (blob `004f8374aa3d16bd959c2d72e75a3dd4b662a004`).

~~~sh
lake exe cache get Mathlib.Data.Nat.Sqrt Mathlib.Tactic
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
python3 Yamamura/Research/check_eleven_dyadic_scales.py
~~~

The Python check independently computes the critical sums as powers
of affine maps. For e=8,…,256 it checks the first, middle and last
construction indices (deduplicated per scale), plus both residue
tests on all odd root classes modulo 110. This is a control, not an
assumption of the formal progression theorem. Universal coverage of
all hard roots, even within one window, remains open.
