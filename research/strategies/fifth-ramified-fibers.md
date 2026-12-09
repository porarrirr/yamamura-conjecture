# Ramified lift fibres preserve the fifth-band square class at 11

Let `n=s²`, with `s` odd, including `11 | s`, and `5·11^e ≤ n < 6·11^e`.
Set `a=v₁₁(n)`, `P=11^a`, `r=n/P`, `b=floor(n/11^(e−1))−55`,
and `I_j=1` if `j | s`, otherwise zero. With the two nonzero rows
`L_b,N_b` from #354, the actual rational discriminant satisfies

    v_11(disc(F_n)) = a+P(I_5+2I_3)-e(n-1),
    χ(normalized unit) = χ((-L_b)^I_5 N_b^I_3).

In particular the 11-adic nonsquare criterion has **no** exception
when `11 | s`: it applies if `5 | s`, or if `3 | s`, `5 ∤ s`, and
`b ∈ {0,1,2,3,5,6,9,10}`. In all other cases the discriminant is
a square in ℚ₁₁, not necessarily in ℚ. The fifth band contains no odd
square at `e=1`.

## Fibre lemma: general odd prime, any band

Let `p^e ≤ n < p^(e+1)`, `a=v_p(n)`, `P=p^a`, `r=n/P`, and write
`A=p^e F_n ∈ ℤ_p[X]`. Take `t ≥ 1` with `a+t ≤ e+1`.
Every nonconstant term whose exponent is not divisible by `P`
has coefficient in `p^t ℤ_p`: if `P ∤ j`, then `v_p(j) ≤ a−1`
and `e−v_p(j) ≥ t`. Thus `A(X) ≡ B(X^P) (mod p^t)` for some
polynomial `B`. The same holds for the integral polynomial
obtained by clearing the denominators with `lcm(1,…,n)` instead.

Choose a finite splitting extension `K/ℚ_p` for the nth roots
of unity, and normalize `v(p)=1`. Each nth root is uniquely
`ζ·ξ` with `ζ ∈ μ_r` and `ξ ∈ μ_P`. The polynomial congruence
gives `A(ζ·ξ) ≡ A(ζ) (mod p^t O_K)`. If every `A(ζ)` has
valuation less than `t`, each ratio `A(ζ·ξ)/A(ζ)` is a unit
reducing to 1 in the residue field. The product of these ratios,
omitting `(ζ,ξ)=(1,1)`, belongs to ℚ_p: it is the quotient of
two Galois-invariant products. It therefore belongs to
`1+pℤ_p`, so is a square in ℚ_p for odd `p`. Consequently the
actual critical product is in the same local square class as

    A(1)^(P-1) * (∏_{ζ∈μ_r, ζ≠1} A(ζ))^P,

and has exactly the valuation of this expression. Since `P`
is odd, the square class is just that of the **tame critical
product of A**. This is not substitution of `F_r` for `F_n`;
the coefficients and digit `b` still use `n`. No distinct
reductions of the actual nth roots are assumed.

`RamifiedLogFiber.coeff_dvd_outside_fiber` and
`RamifiedLogFiber.eval_eq_on_fiber` formalize the integral
coefficient and evaluation congruences in any commutative ring
where `p^t=0`. The normalized valuation and square-class
transfer above are paper arguments, not yet Lean endpoints.

## Fifth band

If `a ≥ e`, the band forces `n=5·11^e`, impossible for a
square. Thus `a ≤ e−1` and the fibre lemma applies with `t=2`.
Also `r=(s/11^(a/2))²`, so the conditions `3 | r` and `5 | r`
are equivalent to `3 | s` and `5 | s`, respectively.

At the tame roots use the arithmetic of #354: `A mod 11 = H_5^q`,
`q=11^e`, and `H_5=X(X−4)^2 Φ_3(X)/5`. The singular evaluations
are the order-five lift (valuation 1) and the two primitive cube
roots (each valuation 1), when present. Their first divided
residues are `L_b` and the two coordinates whose norm is `N_b`.
At 1 the evaluation is a unit because `H_5(1)≡1`. The
complementary determinant is evaluated at the rth roots, so the
complement calculation from #354 with `r` in place of `n` gives
character `(−1)^I_5`. This only needs `11 ∤ r`, not `11 ∤ n`.
Finally the factor connecting the critical product to the actual
discriminant is `n·11^(−e(n−1))`. It is a square with valuation
`a−e(n−1)`, yielding the stated formula.

## Reproduction and scope

The replay checks **33,228** exact tame complementary determinants
and compares both digit tables. Three controls loop over every
original coefficient index rather than applying the sparse formula.
In the hard dyadic quarter at `e=7,k=26`, these actual degrees
give new ramified instances of the criterion:

| s | n=s² | v₁₁(disc)+e(n−1) | normalized unit character |
|--:|--:|--:|--:|
| 10065 | 101304225 | 365 | +1 |
| 10131 | 102637161 | 244 | −1 |
| 10175 | 103530625 | 123 | +1 |
| 10285 | 105781225 | 14645 | +1 |

The same replay checks controls with no singular root and with a
singular cube pair but square unit. This is not a universal witness
for the whole third dyadic quarter.

Dependencies: unchanged artifacts `PAdicBandReduction.lean` (blob
`6eccea0f241193eee91dc8e907ffbff6c6d29dfc`) and
`check_eleven_fifth_singular.py` (blob
`6f286376fa09be4957d63497eead57e5987968ad`) from #354 head
`8b967f0f30ceec73d8630b2cd2933fdc09134224`. Root issue #1; no
selected route or proof-graph change. First remaining formal goal:
transfer the congruence to the square class of the true critical
product, including the multiplicity of every tame fibre.

~~~sh
lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Tactic
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
python3 Yamamura/Research/check_fifth_ramified_fibers.py
~~~

## Kernel-checked transfer and actual ramified cube-only endpoint

`RamifiedFiberTransfer.eval_difference_le` proves the valued-field
inequality directly from the coefficients, not from an assumed
splitting or a rational harmonic seed. The result
`resultant_squareClass_on_fibers` enumerates all root pairs with
primitive roots in the p-adic algebraic closure, groups the product
with the correct multiplicities, descends its relative norm bound
to ℚ_p, and applies the odd-prime square criterion there. This
generalizes the comparison step of #345 to evaluations of the
**actual same degree-n polynomial** on both sides. Existing
root-indexing, product perturbation and p-adic close-quotient
lemmas come from the exact #345 head
`e1664526b3aef1b3a1f50834f22a70518329a125`. The theorem
`RamifiedActualFiberDiscr.discr_nonsquare_of_tame_fiber`
then transfers nonsquareness to the actual rational discriminant.

`RamifiedFifthCubeEnd.discr_nonsquare_fifth_ramified_cube` verifies
all eight nonsquare digits for the ramified cube-only case.
The tame resultant has valuation exactly two. Both distinct
primitive cube roots reduce the actual evaluation by at least one
power of 11; any root of valuation two or higher would force a
third power in the tame resultant. This proves the strict depth
hypothesis uniformly, without factoring the large polynomial.
The normalized tame resultant is nonsquare modulo 11, hence
nonsquare in ℚ₁₁. The ramified degree `10131²=102637161` is
kernel-checked by `hard_example_10131`.

The cube-prefix and norm artifacts are copied unchanged from exact
#354 head `be794c1c3d616ef9b69c2ac6da8415104d302a8f`.
The complement proof is separately generalized in
`RamifiedCubeComplement`: its geometric polynomial uses the
tame degree, but its cleared numerator still uses the true degree.
Remaining formal work: the ramified order-five branch and the
positive local-square cases in the initial paper classification;
no arbitrary-degree conclusion is asserted.

## All nonsquare branches now connected

`ElevenFifthActualFull.discr_nonsquare_fifth` has no unramified
hypothesis. For any odd root `s` in band five, it proves the
actual rational discriminant nonsquare when `5 | s), or when
`3 | s` and the next digit belongs to one of the eight listed
classes. It explicitly obtains the 11-free square part and
rules out an endpoint `s²=5·11^e`; this ensures adequate
precision at every ramified scale. This also removes the
redundant lower bound `e ≥ 2` by proving no candidate exists
in the first scale.

The split-only branch `RamifiedFifthSplitEnd` proves the actual
tame resultant has odd valuation one by using the lifted order-five
root modulo 121. That valuation alone excludes any tame evaluation
of depth two. In the simultaneous branch
`RamifiedFifthBothEnd`, the tame cofactor has valuation one and
the exact norm of the cube orbit has valuation two; both cube
values individually have valuation one. This rules out depth
two at all other tame roots as well. The resulting valuation
three is nonsquare in ℚ₁₁. Both branches use the general ramified
fibre transfer rather than incorrectly testing only the tame
part of the original polynomial.

The formal hard examples now include the ramified degrees
`10065²=101304225` (both orbits), `10131²=102637161` (only
the cube orbit, even valuation), and `10175²=103530625` (only the
order-five orbit). The complementary local-square cases and the
quantitative universal selection of a witnessing prime in other
bands are not part of this Lean theorem.
