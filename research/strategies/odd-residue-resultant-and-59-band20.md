# Odd residue degree projection and a ramification-stable 59-adic band

Related: #1, #531 (odd-order subgroup projection and pointwise witness),
#529 (a different 59-adic family). This does not close the Q3 odd-square
obligation. The priority remains a selector that works for every Q3 odd square.

## Resultant projection

Suppose a monic polynomial over `ℤ_[p]` is written as a product of monic
factors `Q`, each with irreducible reduction. For a nonzero remainder
`R = F mod Q`, write `R = p^k U` where `k` is the minimum coefficient
valuation. Then `U mod p` is nonzero, has degree less than `Q mod p`, and is
coprime to it. It follows that `Res(Q,U)` is a unit. Reduction of the
resultant allows degree padding because the left input is monic. Thus
`v_p Res(Q,F) = (deg Q) k`. Multiplying the factor resultants shows that
only odd-degree factors matter modulo two. The accompanying Lean module
proves this finite-list projection over the padic integers, assuming
nonzero remainders. This is the setting of #531 when `p ∤ n`: the usual
Hensel factorization applies to the separable reduction of
`G_n=(X^n−1)/(X−1)`. At a root of tame order `m|n`, the residue degree
is `ord_m(p)`, odd exactly when `m` divides `p^h−1` for some odd `h`.
Thus omitting other orders does not require them to be nonstationary.

Independent replay of the C++ source at #531 head
`3541c295da7a959e00c94d05519e388aa05753c5` checked 4,782,968 projected
nonidentity roots at `n=15309², p=2219297617`. The only stationary
projected root was 936213578, of order `3^14`, with nonzero depth-one
normalized digit 38603528. This certifies odd parity, not necessarily
valuation one, since omitted factors could contribute positively.
The Python remainder replay also checks a nonempty omitted sector at
`n=21,p=41`: `[1,11,1]` has depth-one digit `[1,33]` but contributes even
valuation.

## Uniform leading digit 20 at p=59

**Claim.** Let `n=s²` with `s` odd and divisible by 29. If
`20·59^e ≤ n < 21·59^e`, then the discriminant of
`F_n=1+Σ_{j=1}^n X^j/j` has odd 59-adic valuation. No hypothesis
`59 ∤ s` is required. In particular the claim applies throughout the
intersection of this family with the third dyadic quarter.

Write `p=59`, `a=v_p(n)` and `d=n/p^a`. Here `a` is even, and
`d≥29²>p`, so `e−1≥a`. Also `e≥2`: the first band `[20,21)` has no
square, and `[1180,1239)` lies strictly between the squares of two
consecutive multiples 29 and 58 of 29. Put `A=p^e F_n`. Modulo `p`, its
reduction is `(X H_20(X))^(p^e)`, with
`H_20=Σ_{j=1}^{20} X^(j−1)/j`. In particular `H_20(1)=30≠0`.
The exact factor and order tests in `band59_mask()` show the only roots
of odd multiplicative order of `H_20` are 53 (order 29) and the two roots
of `X²+18X+41` (order 435, residue degree two). The tests multiply the
displayed factors, check Frobenius on each quotient, and use polynomial
gcd with the odd part of `p^f−1` for the omitted factors. The quadratic
is irreducible since 42, its discriminant mod 59, is a nonsquare.

In the splitting field each root of `X^n−1` has a unique expression
`τξ` where `τ^d=1`, `ξ^(p^a)=1`. The residue of `τξ` is that of `τ`.
Modulo the ideal `(p²)`, the constant in `A` vanishes and all surviving
terms have exponent divisible by `p^(e−1)`. Hence they cannot
distinguish the wild lifts. At the order-29 root, its tame lift in Q_p
is represented by `z=53 mod p²` since `53^29=1 mod p²`, and
`z^(p^(e−1))=z`. If the next digit of `n` is `b`, the resulting
normalized first digit of `A(τξ)` is

```
22 + Σ_{i=1}^b 53^(20+i)/i mod 59.
```

The base value is the weighted sum up to `20p` modulo `p²`, namely
1298, and the 59 possible normalized digits are all nonzero. The second
Lean module checks this finite arithmetic using verified inverse lists,
a Horner sum and the digit recursion. Therefore the order-29 root has
valuation exactly one at each of its `p^a` lifts, giving an odd total.
For the order-435 roots, if present, the p-power Frobenius on the tame
part interchanges the two roots. In a finite splitting field over Q_p,
any automorphism lifting this Frobenius bijects their wild lifts and
preserves valuations. Each aggregate over the `p^a` wild lifts is the
valuation of their product in the unramified tame field (take the norm
from its compositum with the wild cyclotomic field if `a>0`), hence is
an integer. Thus the two equal aggregates yield an even total, even
when individual depths are larger than one or fractional. Nonstationary
roots give zero. The `1` root is excluded from `G_n` and is not stationary
anyway. All evaluated factors are nonzero, since any zero at a root of unity
in a p-adic field would descend to a zero at a complex root of unity.
For a complex root `ρ` on the unit circle, for `ρ≠1`,
`(1−ρ)F_n(ρ) = 1 − Σ_{j=2}^n ρ^j/(j(j−1)) − ρ^(n+1)/n`.
The positive weights sum to one, so equality to zero requires all
powers in that sum to equal one, which is impossible for consecutive
exponents unless `ρ=1`. At 1, `F_n(1)>0`.

Finally the resultant expression for the discriminant is, up to sign,
`n · p^(−e(n−1)) Res(G_n,A)` since `F_n'=G_n` and the leading
coefficient of `F_n` is `1/n`. The extra valuation `a−e(n−1)` is even.

## Reproduction and boundary

```
python3 Yamamura/Research/check_odd_residue_projection.py --band59
python3 Yamamura/Research/check_odd_residue_projection.py --case 21 41
lake env lean Yamamura/Research/OddResidueResultantProjection.lean
lake env lean Yamamura/Research/FiftyNineBandTwenty.lean
```

The Python witness needs python-flint 0.9 and SymPy 1.14 (tested on
Python 3.12). It checks both tame orders, every next digit, and three
actual Q3 degrees (unramified linear-only, unramified mixed, ramified
mixed). The arithmetic and abstract unramified projection are checked
in Lean; the mask and worked examples also have exact Python replay;
the full claim, including the ramified Frobenius argument, is a prose
proof, not a Lean endpoint. The family includes infinitely many Q3 odd
squares: start from the mixed example `s=119625` and multiply `s` by
successive powers of 59. The leading digit and 29-divisibility persist,
and the irrational rotation by `log₂(59²)` returns infinitely often to
the open third-quarter interval in log coordinates. This does not select
a witness for the remaining odd squares, e.g. those outside the band.

For the next selection step, there are two independent constraints:
the odd-order mask must meet the tame divisor of the actual degree in an
odd number of odd-residue-degree Frobenius orbits, and those contributing
orbits must have odd summed depth at the actual next digit. In the
depth-one regime, odd orbit count suffices; if no odd-degree stationary
factor is present then this valuation method cannot give a witness at
that prime, even if the stationary mask is nonempty. In particular the
present band has zero valuation parity when the only possible stationary
factor is the degree-two factor, or when the stationary mask is empty.
A uniform solution needs to produce such a prime as a function of
the degree, not enumerate a finite set of bands.

## Lean verification status

Both modules compile under Lean 4.36 and are kernel-checked: `Yamamura.Research.OddResidueResultantProjection` (primitive part existence, monic resultant padding, the primitive-remainder valuation formula `resultant_remainder_depth` discarding even-residue-degree terms in finite Hensel factorizations) and `Yamamura.Research.FiftyNineBandTwenty` (valid inverse certificates at `p` and `p²`, first block digit `1298`, depth-one arithmetic for all 59 next digits). Registered as graph nodes `odd-residue-resultant-projection-input` and `fiftynine-band-twenty-input`. The ramified band theorem and degree-adaptive prime selection remain unformalized.
