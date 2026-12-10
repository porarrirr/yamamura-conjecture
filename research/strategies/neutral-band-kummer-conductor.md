# Neutral-band Kummer conductor obstruction

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7570002734)), #474, #485–#486, #490, #494, #496, #498. Mathematical research, exploration. This upgrades the single auxiliary-odd-support escape of #498 to an analytic lower bound on the **actual** parity support and does not need a ray class probe or any hypothesis on its narrow class group.

## 1. Neutral interval, including non-rational prime-ideal norms

Write D = lcm(1,...,n), K_d = Q(ζ_d), and A_d = D F_n(ζ_d) for each d>1 dividing odd n. If a rational prime p has a power p^e in (n/2,n], it is the leading p-power and the *only* denominator index divisible by p^e. At every place of K_d over p,
```
A_d / (D/p^e) ≡ ζ_d^(p^e)  (mod maximal ideal).
```
All coefficients other than the one at p^e vanish in that reduction, including the constant. If p is odd the right side is a nonzero square: it has order dividing the odd integer d. Hensel lifting shows A_d has the same local squareclass as the **rational scalar** D/p^e at every such place. This also holds when p ramifies or p divides n; separability of the reduction of X^n−1 is not used. An ordinary number-field norm evaluated at a place is the product of all the local norms above it, so taking the norm to a subfield L_d raises this scalar class to [K_d:L_d]. Extension of scalars to a field containing L_d keeps squares square.

Consequently if
```
Z = prod_d N_(K_d/L_d)(A_d) ∈ L*,
```
then in the completions at **all** primes of L over p, its squareclass is the same rational scalar class raised to the same exponent ∑_d [K_d:L_d]. Thus every quotient Z/σ(Z), for σ in Gal(L/Q), is locally square there, even if the exponent is odd. Any even-total product of transforms also is locally square. For a full real push from #496 each L_d has odd degree over Q, so [K_d:L_d] is even separately and Z itself is locally square. For the oriented 3,7 push of #496 the total exponent is even: pure 7-power factors have odd exponent and occur 2b times; exponents at mixed conductors are all even. Its Z itself is therefore locally square as well.

For a prime ideal of L, N(P)=p^f. If n/2 < N(P) ≤ n, apply the argument with **e=f**, not e=1. This allows prime ideals of every residue degree in the analytic argument; there is no need to remove degree ≥2 terms from a count with a possibly small exceptional-zero main term. If p=2 we do not use this criterion. For n in Q3 there is exactly one power of 2 in the interval; for fixed L, the prime ideals over 2 have bounded norm. In the varying-field theorem below, a degree bound instead makes every norm above 2 too small.

## 2. Uniform Kummer conductor lemma

There are absolute effective constants η>0 and n₀ with the following property. Suppose n≥n₀, L is a number field of degree r, and B∈L* is square in L_P for every odd-characteristic prime ideal P with n/2 < N(P) ≤ n. Either B is a square in L or the conductor f of the nontrivial quadratic Hecke character of L(√B)/L satisfies
```
D_L · r^r · N(f_fin) > n^η.                          (1)
```
Here D_L is the absolute discriminant; only the finite conductor appears.

**Proof.** If B is nonsquare, apply [Thorner–Zaman, *A unified and improved Chebotarev density theorem*, Theorem 1.4](https://arxiv.org/pdf/1803.02823) with base L, quadratic extension L(√B), abelian subgroup the whole order-two group, and class the nonidentity element. In their theorem Q is at most N(f_fin) (the only other character is trivial). Under the reverse of (1), both x=n and x=n/2 are in the theorem's range, by taking η sufficiently small. The relative errors can both be bounded by 1/10: the first exponential has a uniformly large negative exponent when η is small; the second does too since r·log 2 ≤ log(D_L r^r N(f_fin)) if r≥2. If r=1 the second tends to zero uniformly as n increases. A fixed bounded parameter (including parameter 1) can be harmlessly replaced in the majorant by max(2, parameter). In particular our range excludes primes over 2 from the interval: r log 2 ≤ η log n for r≥2, hence N(P)≤2^r≤n^η<n/2; for r=1 this exclusion is immediate.

Apart from the common positive factor 1/2, the main term at x is M(x)=Li(x)-θ Li(x^β), with θ in {0,±1} and β the exceptional zero if present. Take Li with lower limit 2 as in the theorem. Uniformly for large n, M(n/2) ≤ (2/3)M(n). For θ=0 use the ordinary Li ratio. For θ=−1 use this ratio separately at n and n^β, since β≥7/8 in the exceptional range (or just a fixed lower bound sufficiently close to 1 after the fixed low-parameter case). In detail β≥1−1/(8 log C) for C=D_L Q r^r≥2, hence β≥1−1/(8 log 2)>4/5; both limiting ratios are at most 2^(−4/5)<2/3, uniformly by Li(x)~x/log x. For θ=+1 substitute u=t^β in Li(x^β). This gives M(x)=∫_2^x (1−t^(β−1))/log t dt + ∫_2^(2^(1/β)) t^(β−1)/log t dt. The latter is a positive O(1−β); the integral on [n/2,n] is ≫ (1−β)n/log n uniformly for β in this range (use 1−exp(−(1−β)log t) ≥ c(1−β) for t≥2). The numerator is nondecreasing, so the ratio of the integrals without the constant is at most Li(n/2)/Li(n); the constant changes it by o(1) uniformly even if β is extremely close to 1. Thus the two Chebotarev counts differ strictly, since 0.9 > 1.1·(2/3). There is an unramified prime ideal of odd residue characteristic and norm in (n/2,n] with nontrivial Frobenius. Such a prime cannot have B square in its completion, contradiction. ∎

For odd P the exponent of the quadratic conductor is exactly 1 if its valuation v_P(B) is odd and 0 otherwise (odd residual characteristic, tame ramification). At a dyadic place with e=v_P(2), the exponent is at most 2e+1, because units congruent to 1 modulo P^(2e+1) are squares by Hensel at 1. In particular if 2 splits completely, the contribution to N(f_fin) from 2 is at most 8^r. The constant for fixed L can be made smaller so that, for all sufficiently large n, any B as above with known nonsquareness has
```
prod_{p odd : some P|p has odd v_P(B)} p > n^c_L.    (2)
```
Indeed each odd p enters N(f_fin) to exponent at most r. This lower bound is on the true odd-valuation radical, not just on possible Frobenius classes. More generally (1) applies to any varying low-complexity field and every nonsquare product of neutral transformed values; it does not assert nontriviality for dyadically silent products.

## 3. The actual real-silent 3,7 degrees

Let n=3^(2a)7^(2b) be in Q3, a,b≥1. Use the actual oriented Z of #496 in the fixed degree-six field L=E·Q(√−7); E is the real cubic field of conductor 63. Let σ act by the cubic rotation. In the label order of #496 the mod-8 words are (3,1,7,7,1,3) for a=1 and (7,5,7,7,5,7) for a≥2. Their mod-4 words agree and are not σ-invariant, so B=Z/σ(Z) is a nonsquare at a split dyadic place, **including the entire real-silent range** a≥2. Step 1 gives all the required neutral primes for B.

Put S_σ(n) equal to the odd primes p≠3,7 at which the actual parity vector (v_P(Z) mod 2) indexed by P|p is not fixed by σ. This is the odd valuation support of B away from 3,7 since v_P(σ(Z))=v_(σ⁻¹P)(Z). The primes 3,7 can cost at most the fixed factor 21 in (2), so for an effective c>0, after increasing the effective threshold, for **every** sufficiently large such n,
```
prod_{p in S_σ(n)} p > n^c .
```
Every prime in S_σ(n) splits in E: otherwise σ fixes each place of L above p, since the cubic part of Frobenius is nontrivial. The low conductors (v_3(d)≤1) are σ-fixed and hence cancel in the quotient; an actual retained d divisible by 63 supplies odd parity at some place. This proves that for *any* pool of odd primes with product ≤n^c, there is an actual nonconstant parity column outside the pool. In particular some such prime exceeds c' log n, by the elementary Chebyshev bound on ∏_(p≤y)p. The whole obstruction from a bounded set, including the saturated p=36847 example of #498, cannot account for the signal at sufficiently large degrees.

There is a sharper identity for the finite conductor away from 2,3,7.
At an inert-over-E prime in S_σ there is one cubic orbit of three
places, all of residue degree two. A nonconstant binary triple has
exactly two changes along the rotation, so the exponent of p in
N(f_fin) is 4. At a completely split prime there are two orientation
triples, of residue degree one; each nonconstant triple contributes
exactly 2. Write R_in for the inert part of the actual radical,
and R_sp,1 and R_sp,2 for the split parts with exactly one or two
nonconstant triples, respectively. Then the odd conductor away from
3,7 is exactly R_in^4 · R_sp,1² · R_sp,2^4, and already this weighted
product must exceed n^η up to a fixed factor. This separates the
true inert and paired budget from a crude count with all six places.

The same theorem detects a missing parity column outside a proposed **small-radical cap**: even if membership of the actual support is not computable, an unconditional subset relation to a cap of radical ≤n^c is impossible. Combined with a bound that holds *under rational squareness*, it would prove nonsquareness. This is stronger than the former requirement that a cap contain at least one prime or that one specified probe mark a prime. It is separate from the finite joint product budgets of #438.

## 4. What remains, and one additional orientation filter

The theorem allows both inert-over-E and split-over-E columns, and says nothing about their rational angular units, nor whether rational weights cancel. An even column remains even no matter how large its prime. For example the abstract parity word (1,1,0) above a split rational prime in a cubic field has even total weight but nonzero rotation difference. A single odd valuation at an inert quadratic place also has even rational weight. Neither implication can be reversed.

For a **fully split** filter use the double difference
`C=(Z/τ(Z))/σ(Z/τ(Z))`, with τ complex conjugation.
Its odd parity support away from 3,7 is confined to primes splitting
completely in L: any nontrivial decomposition subgroup of the cyclic
group of order six contains either σ or τ, and the corresponding
difference kills the parity vector. A single τ-difference alone would
still allow primes of residue degree three. If C is nonsquare, its
fully split radical exceeds n^c for all degrees above the threshold.
This doubles the exclusion without needing to know the rational
angular unit.

When a=1, the two orientation words give Z/τ(Z) at the three labels
as (5,1,5) mod 8, duplicated on the other orientation. Rotation
gives a nonsquare dyadic label for C. Hence **every sufficiently large
Q3 degree with a=1** has a fully split actual parity radical >n^c,
not just one marked prime. For a≥2 the dyadic copies coincide, so this
argument does **not** prove C nonsquare in the real-silent family.
It works on an infinite real-silent control subfamily: at the
p=883 window of #498 the unique singular root is split and has order
441 and depth one. It yields a single odd place in Z; the four places
from the identity, σ, τ and στ are all distinct and contribute odd
valuations to C. The same holds on each occurrence of that window
with the same leading digits. These degrees were already known to
have nonsquare rational discriminant.

Neither the cubic rotation nor the double difference can exclude all
even rational columns. The first remaining obligation is to bound
the radical of the actual inert + paired + omitted-conductor cap under
an assumed rational square, or to force a nontrivial class whose
conductor support is confined to uncancelled rational columns. No
universal Q3 proof is claimed.

## Verification

Lean module `Yamamura.Research.NeutralBandKummer` covers the top-power inference, scalar square cancellation, parity difference, and finite dyadic ratios. The harmonic local norm argument and the analytic lemma using Thorner–Zaman are written proofs. See the Python replay for exact controls at genuinely non-rational prime-ideal norms.

At n=3^6·7^4=1750329 the rational primes 107,109,113 have residue
degree 3 in L and norms 1225043,1295029,1442897 in the neutral
interval, even though the rational primes themselves are far below n/2.
At n=3²·7^8=51883209 the same holds with residue degree 6 for p=19 and
norm 47045881. The small actual n=441 rows additionally test p=3 and 7
dividing n. Run:

```sh
python3 Yamamura/Research/check_neutral_band_kummer.py
lake env lean Yamamura/Research/NeutralBandKummer.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

## Lean verification status

`Yamamura.Research.NeutralBandKummer` compiles under Lean 4.36 and is kernel-checked: a residue-degree prime power in the upper half `(n/2, n]` is itself the leading power — the neutral leading band input — even scalar squareclass collapse, neutral ratio extraction, zero-column invariance, cubic orientation changes, and double-difference vanishing requiring complete splitting. Registered as graph node `neutral-band-kummer-input`. The Thorner–Zaman analytic theorem and local-to-global arithmetic transfer remain written proofs.
