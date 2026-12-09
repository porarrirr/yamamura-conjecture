# Two Frobenius branches at the upper edge of band three

Refs #72 (quadratic third-band recurrence), #103/#104 (fourth-band
Frobenius), #224 (near-third second band), #347 (formal finite
hard-quarter block). This is an exact character formula, not a
prime-existence claim.

Let n=s² be an odd square, p an odd prime different from 3, 11 and
13 with 3p<n<4p and n<p², and put r=4p−n. Then r≡3 (mod 8).
Let u_0=2, u_1=−3, u_{j+2}=−3u_{j+1}−12u_j.
The following formula computes the local unit square character,
with zero interpreted as inconclusive.

- If (−39/p)=1 and r=3, the normalized critical residue is 1, so
  this witness test cannot work.
- If (−39/p)=1 and r≥11, take k=r−4 and
  B=2^k+6^k−u_k. The character is (33 B/p).
- If (−39/p)=−1, take k=r+4 and
  B=6^k+3^8·2^k−3^4 u_k. The character is again (33 B/p).

In both nontrivial cases the monic small resultant itself is
2B/(11·6^k) modulo p. In particular, the nonsplit branch at r=3
has character (5599/p), since 33B=3^8·11·509. This is a different
branch from the split-case obstruction.

## Derivation

The mod-p reduction of pF_n is H_3(X)^p, with
H_3= X+X²/2+X³/3 = (X/3)·(X²+(3/2)X+3).
The norm of X over the geometric critical roots is 1 for odd n,
and the scalar 1/3 contributes an even power. Taking the p-th power
does not change rational finite-field residues. Also the exact
discriminant scale n p^(-(n−1)) is a rational square. Thus the local
criterion is the character of the **monic** quadratic resultant
Res(X²+(3/2)X+3, G_n).

Write α,β for the two roots. Their product is 3; the denominator
(α−1)(β−1) is 11/2. Defining u_j=(2α)^j+(2β)^j gives exactly the
recurrence above. The numerator of the resultant is
3^n−(α^n+β^n)+1. The discriminant of the quadratic is −39/4, so
Frobenius fixes its roots in the split case and swaps them in the
nonsplit case.

In the split case α^n=α^(4−r) and likewise for β. If r=3,
the two geometric factors are simply 1. Otherwise α^n=α^(−k),
β^n=β^(−k), and the numerator times 6^k is B.
In the nonsplit case α^n=β^4α^(−r)=3^4 α^(−k), and likewise for β.
The product of the powers is 3^(8−k) and the trace is
3^4 u_k/6^k, so multiplying the numerator by 6^k gives the other B.
Since k is odd, the unit 2/(11·6^k) has the square class of 33.
These formulas only use the bounded offset r; no exponent n is
required.

## Exact controls and unresolved step

The Python script uses independent full-exponent companion matrices
to check both Frobenius branches, including r=3 in each branch, and
rechecks the third-band primes used for all 284 hard odd roots in
the #347 extension. This is an arithmetic replay of the formula,
not a Lean declaration. The first formal step is to reuse the
verified quadratic resultant representation and exchange the
full exponent for the appropriate Frobenius branch.

A uniform witness theorem still has to find suitable primes
p=(s²+r)/4 with their character negative; fixing finitely many r
does not prove simultaneous primality or cover every large s.
This PR makes no such assertion and leaves the fixed target and
proof graph unchanged.

~~~sh
python3 Yamamura/Research/check_near_fourth_third_band.py
~~~

## Lean formalization and two new singularity obstructions

`Yamamura/Research/NearFourthThirdBand.lean` derives the scaled split
and swapped identities over the actual monic quadratic resultant, proving
the Frobenius alternatives for both roots and mapping the resultant back
from the algebraic closure. This does not require distinct roots to
factor the resultant; the nonzero discriminant is used only for ruling
out a singular swapped-branch residue. The two nonresidue transfer
theorems then use the exact coefficient/resultant/discriminant bridge.
In particular `discr_nonsquare_swap_offset_three` uses the signs of
−39 and 5599 alone, and `thirdBand_split_offset_three` checks the
exceptional split formula. No geometric value is inverted.

The nonsplit zero-residue hypothesis would force both roots to have
order dividing n. Their ratio is nontrivial and has order dividing p+1
by Frobenius, so gcd(n,p+1)=1 rules out the singular case. Also their
product is 3, so odd n and (3/p)=−1 rule out this case independently.
Both obstructions are Lean theorems, and neither asserts that the
resulting nonzero residue is a nonsquare.

`NearFourthThirdBandExamples.lean` verifies the genuine split zero
at n=225, p=61, as well as a 47-digit hard odd-square degree
n=188894659314785808547841² in dyadic quarter k=154. Its prime is
8920298079412249256614381756389001995296440321, offset 3, and both
required signs are −1. All six nontrivial recursive Lucas checks and
both Euler checks compute in the kernel, using fuel-based modular
power rather than introducing a degree-sized polynomial, checking by
compiled code, or assuming primality.

Exact prerequisites brought into this branch, unchanged:

| Source | Commit | Module | Blob |
| --- | --- | --- | --- |
| #202 | 528846c1bbd1ff21fc23293dbce721190171aadb | BandResultantCompression | 531f5d5269297903d7335b185c27612a94176405 |
| #202 | 528846c1bbd1ff21fc23293dbce721190171aadb | BandResultantIntegration | f5f31efe640c6e61ff130d8dc7e9341030d7ae02 |
| #106 | e181c43eeee89d9cefc434091d44575d518e43f6 | PAdicBandReduction | 6eccea0f241193eee91dc8e907ffbff6c6d29dfc |
| #124 | a7ee29cfa3b6bdcb0758b0ff7700d795343253bc | DiscriminantObstructions | 004f8374aa3d16bd959c2d72e75a3dd4b662a004 |

The formula is now formally linked to the actual discriminant
`(Yamamura.truncatedLog n).discr`. Uniform choice of a witness prime
is still not proved. For verification:
~~~sh
lake exe cache get Mathlib.FieldTheory.AlgebraicClosure Mathlib.Tactic.Primality.Lucas
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
python3 Yamamura/Research/check_near_fourth_third_band.py
~~~
