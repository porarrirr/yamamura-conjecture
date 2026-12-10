# Two partial-inversion cuts and the fixed 189 block

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7570612998)), #479/#485/#494/#496/#498/#500. Mathematical research; exploration. We use the actual harmonic values, not an independent sign model.

## 1. Keep both quadratic labels

Let n=3^(2a)7^(2b), a,b≥1, be in Q3. Write K_d=Q(ζ_d), D=lcm(1,…,n), and A_d=D F_n(ζ_d). Put M=K_63, g_d=gcd(d,63), and form
```
W = prod_{d|n, 21|d} N_{K_d/K_{g_d}}(A_d) ∈ M.
```
Every index [K_d:K_{g_d}] and [M:K_{g_d}] here is odd. Thus the rational norm of W has the squareclass of all actual mixed factors, including d=21; pure 3- and 7-conductors are kept separate.

In G=Gal(M/Q)≅C_3²×C_2² let H=⟨4⟩={1,4,16} and P={1,8,55,62}. Here τ_3=8 reverses the 3-part only, τ_7=55 reverses the 7-part only, and τ=62=τ_3τ_7 is full inversion. Set B=M^H (degree 12), E=M^(HP) (degree 3, the real cubic of conductor 63), and Z=N_{M/B}W. Use σ=−5 mod 63 for an order-three generator of the cubic quotient. Write Δ_g X=X/g(X), and use it on squareclasses as the linear operation 1+g.

## 2. Exact mixed unit through mod 8

Let m=2^k≤n<2m and w=ζ_63^(m/4). The Q3 truncated log, with leading monomial removed, is
```
U(z) = 1 + 2(z^(-2) − z²) + 4(z^(-3) + z^(-1) + z)
```
modulo 8, with z=ζ_d^(m/4). The omitted monomial is an odd-order root and therefore a square. The odd clearing scalar D/m contributes to W with even total exponent: there are (2a)(2b) mixed terms, each with odd relative degree. In particular it can be dropped for the mod-8 squareclass computation.

For a prime-power layer r=3 or 7 dropped from the conductor, the r conjugates have z replaced by z times each r-th root of unity. If u=z^(-2)−z² and v=z^(-3)+z^(-1)+z, their trace of u is zero and of u² is −2r; hence the sum of pairwise products of u is r. The trace of v is zero for r=7, and r z^(-3) for r=3. Their product gives 5 at a 7-layer and 1+4(1+z^(-3)) at a 3-layer, modulo 8. Dropping a further 3-layer kills the remaining primitive monomial by trace. Taking the 7-layers first is allowed by transitivity of norms: all j≥2 contributions are the scalar 5 with even multiplicity 2a(2b−1); for j=1, the scalar 5 occurs once for every i≥3, also an even count. Thus
```
W ∼ U(w³) U(w) · (1+4w^(-1))^ε       (mod 8 up to squares),
ε=0 for a=1 and ε=1 for a≥2.
```
The last monomial belongs exactly to the actual d=189 factor, not to a pure conductor. This computation is consistent with the full real and degree-six oriented words of #496, but preserves the extra quadratic labels.

## 3. Both partial filters retain actual large support

Since ⟨2⟩=H⟨τ_3⟩, the dyadic residue degrees are 6 in M, 2 in B and 1 in E. The residue field of M is F_64. In it, denote the image of w again by w. The first mod-4 bit of W after the displayed normalization is
```
u(w)=w²+w^(−2)+w^6+w^(−6).
```
It is invariant under full inversion. For either t=τ_3 or τ_7 the first digit of Δ_t Z is ∑_(h∈H)(u(w^h)+u(w^(th))). In three cubic labels (1,5,25), using a primitive root of X^6+X+1 in F_64, the exact resulting word is (0,1,0) for **both** t. It is constant on the quadratic orientations. Rotation by σ therefore gives a nonzero first digit for both actual classes
```
C_3 = Δ_σ Δ_{τ_3} Z,      C_7 = Δ_σ Δ_{τ_7} Z.
```
Hence they are nonsquares in B (a unit of residue 1 that is square has first digit zero in an unramified dyadic completion). Choosing another primitive root, or the common power m/4, permutes the labels and cannot alter nonconstancy.

At an odd good prime the parity vector of Z is indexed by G_B/D_p, where G_B=C_3×P and D_p is the decomposition subgroup. If p does not split in E, D_p contains σ, so Δ_σ eliminates it. If D_p contains τ_i, Δ_{τ_i} eliminates it. Consequently the odd support of C_i away from 3,7 is restricted to the rational classes p mod 63 in H times (P minus τ_i). At 3 and 7, σ belongs to the decomposition subgroup as both primes ramify in the cubic E; hence the σ-difference eliminates those places as well. The normalized monomial reduction in the upper-half prime-ideal norm interval from #500 applies also to these actual class quotients and to all fields below. Since B is fixed, **each** of the two restricted support radicals exceeds n^c for an effective c>0 and all sufficiently large Q3 n in this family. In particular the entire 7-only sector, not just p=36847, can be excluded while retaining an actual large support even throughout a≥2. The 3-only sector can separately be excluded. This does not exclude their common full-inversion sector.

## 4. Exact limitation of linear filters; actual independence window

For any coefficients in F_2[G_B], annihilating **every** valuation-parity vector at primes with decomposition group ⟨t⟩ requires membership in the kernel of F_2[G_B]→F_2[G_B/⟨t⟩]: the target acts on its regular permutation module faithfully. This kernel is the ideal (1+t). For any two distinct nontrivial t in P the intersection of these ideals is generated by T=1+τ_3+τ_7+τ. Indeed one can separate each cubic coefficient, and invariance under the two independent translations then forces all four Klein coefficients to agree. Thus all such linear filters that kill two complete even sectors also kill the third, and factor through the full P-trace. This statement concerns filters killing arbitrary local columns, not filters whose design uses the actual harmonic support.

In the real-silent case a≥2 this full-trace lift gives no dyadic rescue. Indeed U(z)U(z^−1)=1+4(z+z^−1+z³+z^−3) mod 8. For W·τ(W) the combined digit is w^9+w^−9: the two w^±3 terms cancel and the d=189 correction cancels w+w^−1. This ninth-power pair is fixed by τ_3 (and is in F_8 at 2), so taking the remaining τ_3 norm makes the **full** mixed P-trace ≡1 mod 8 after normalization, even in the natural real odd field M^P before the H norm. Also W·τ(W) itself is locally square in M, since the absolute F_64/F_2 trace of an F_8 element is zero. This last square criterion follows by writing a prospective square root as 1+2x and applying Hensel to x²+x=v. The H norm therefore shows that C_3 C_7 is dyadically square in B (its squareclass is the full-inversion difference with one translation and the cubic difference).

Globally C_3 and C_7 need not coincide. At the actual p=36847 windows of #498 there is exactly one depth-one quadratic orbit (order 441), p≡τ_7 mod 63. Its image in B has residue degree two, and the relative residue degree in K_441/B is one (view K_441 as containing B), so exactly one odd place survives in Z. The τ_7 difference kills it, whereas the τ_3 and then σ differences give four distinct odd places, since the quotient by ⟨τ_7⟩ has independent τ_3 and σ translations. Thus C_3 C_7 is nonsquare on both recurring actual windows, including the seed at which the rational unit at 36847 is square. The conductor argument applies also to this third class on those windows: its large support misses the full-inversion sector. The three filtered supports are not claimed disjoint.

## 5. A fully split large-support theorem for an actual single conductor

For a≥2 the factor Y=N_{K_189/E} A_189 is present. The top cubic layer gives 1+4(1+w^−1), and the constant dies in the even-degree norm from K_63 to E. On the three cubic labels the exact digit ∑_(j∈HP)w^(gj) is (1,0,1). Thus Δ_σ Y is nonsquare at 2. The complementary mixed E-norm N_{B/E}Z / Y has the **same** dyadic word, since the full mixed norm is dyadically square in this range. Its rotation also is nonsquare.

Any odd valuation of either rotation away from 3,7 requires complete splitting in B. Indeed first p must split in E to survive rotation; then nonsplit in B/E means relative residue degree 2, giving even valuations by the local ideal norm. Both Y and the complement are norms from B (the Y factor is N_{B/E} N_{M/B} N_{K_189/M}A_189), so this applies separately. By #500 **both actual blocks** have fully-split parity radicals >n^c, uniformly throughout sufficiently large real-silent Q3 degrees. This identifies two exact blocks whose signals cancel at 2; it does not say that their odd supports coincide. It provides a targeted sufficient route: under rational squareness every active prime for the 189 rotation must either have an even-total 189 column (nonconstant cubic word with two odd labels) or have an odd 189 total canceled by the other mixed or pure factors. Thus a radical upper bound below n^c for the union of those actual within-189 and cross-block collision primes would yield a contradiction. No such bound is proved here. The purely rational even-column issue remains even at fully split primes.

## Checks

```sh
python3 Yamamura/Research/check_klein_inversion_filters.py
lake env lean Yamamura/Research/KleinInversionFilters.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The replay computes the two finite-field words and the vanishing full trace, verifies the layer products in actual cyclotomic quotients modulo 8, checks the three Frobenius classes used as controls, and exhausts the binary Klein group algebra test. Lean verifies the finite dyadic data and the Klein masks; the norm calculations and analytic use of #500 are written proofs. The 36847 station calculation is credited to #498.

The [new actual p=701 controls](../failures/q3-three-only-inert-angular-rescue.md)
test the third, 3-only sector. In both recurring Q3 windows the complete
depth-one stationary orbit has order 189; it is visible to C_7 and killed
by C_3, opposite to p=36847. The two rational angular units are 676
(square) and 305 (nonsquare). Thus C_3C_7 is also globally nontrivial on
both new windows. The fully-split 189 filter in §5 deliberately misses
this prime even though the station comes from that very conductor.

## Lean verification status

`Yamamura.Research.KleinInversionFilters` compiles under Lean 4.36 and is kernel-checked: binary field arithmetic modulo `X^6+X+1`, partial row digits, conductor-189 trace rows, the full-trace silence of double inert-direction killing in the real-silent range, Klein mask direction separation, and the p = 701 angular symbol arithmetic. Registered as graph node `klein-inversion-filters-input`. Norm, analytic and recurrence bridges remain written proofs.
