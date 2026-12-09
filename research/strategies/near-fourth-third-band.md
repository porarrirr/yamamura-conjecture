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
