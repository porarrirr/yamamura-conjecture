# Close the ninth harmonic jet exception by negative Pell descent

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7650988147). Follows #770, #774 and #775. The exact ninth-digit equality no longer has an exceptional strict-Q3 odd square. It is not a proof of the requested odd-prime sign incompatibility.

## No exceptional large degree
The last possible exception from #775 would be
```
3s² + 5 = 19·2^d,     d=k−2, M=2^k≥2048.
```
Modulo 3, d must be odd. Put d=2e+1 and x=3s, y=2^e. The
equation becomes x²−114y²=−15. Every integer point with
y>0 on this conic has y≡2 (mod 4).

Here is an elementary descent, without any Pell solution
parameterization or logarithmic bound. Replace x by |x|.
The norm-one pair (1025,96), satisfying
1025²−114·96²=1, induces
```
x' = 1025 x − 10944 y,
y' = 1025 y − 96 x.
```
It preserves the equation and y'≡y mod4. If y≥9, then
(1025 y)²−(96 x)²=y²+15·96²>0, so y'>0. Moreover
(96 x)²−(1024 y)²=2048 y²−15·96²>0 for y≥9,
so y'<y. Replace x' by |x'| and descend.
The remaining ranges 1≤y≤8 and 0≤x≤85 contain only
(x,y)=(21,2); this is a small exact enumeration.
Thus y has 2-adic valuation exactly one globally.
The positive exceptional equation has just d=3,s=7:
for power-of-two y, y≡2 mod4 forces y=2.
It cannot occur in the M≥2048 range. The Lean module
checks the actual descent and the original exponential
equation's exclusion for d≥5.

## Actual scope boundary: upper-half residue equality is not an odd sign criterion

The weighted envelope from #775 for mod 256 required only
`3M/2<n<2M` and n≡1 mod8, not the strict Q3 upper bound.
At valuation one the exponent shifts still have sizes M/2;
for higher valuation the shift is smaller than M. The
same envelope, cyclic index range −2≤j≤1, and residue
exclusion therefore apply throughout the upper half.

For M≥2048 the same ninth-digit calculation applies on
this larger domain. The possible exceptional equations
are unchanged and all force n<7M/4, so none occurs in
the fourth quartile. Combining the descent above with
#775's other two exclusions proves the equality
`J2=J3=J4=J5=−W/A(1) mod 512` at every upper-half odd
square with M≥2048. The eighth digit holds from M≥1024.

An especially sharp control uses the exact same *normalized*
jet residues at the actual 41² (strict Q3, complete C=1
by #755) and 45² (fourth quartile, full simultaneous
collision match by #770). In both cases M=1024, and
`(J_e A(1)/W)_(e=2..5)=(511,255,511,511) mod 512`.
These are computed directly from the fixed harmonic
coefficients by sparse cyclic inverse. The full unnormalized
residues are different, and so are the dyadic norm classes:
W≡129 and 429 mod512, respectively. Thus this is an actual
counterexample to using **only the normalized four residues**
to determine the odd collision products without quartile or
other data, not an in-Q3 counterexample and not a refutation
of the larger invariants involving W. The second case does
have a distinct nonsquare witness at 29.

## Replay
```sh
python3 Yamamura/Research/check_dyadic_pell_descent.py
python3 scripts/verify.py
```
Python checks the small exact base range, both signed
descending orbits through 22 heights, and eight actual
upper-half dyadic jet profiles. For raw W residues it uses
Newton trace identities for det(I+2D), retaining the precise
extra powers of 2 needed for the integer divisions; the
normalized trace profile also comes directly from the cyclic
inverse without needing W. Lean verifies the negative Pell
descent and the elimination of the original exception. The
weighted envelope extension is written as in #775.
The remaining problem is to control the odd-prime Jacobis
on the complete support or force a separate nonsquare witness.
