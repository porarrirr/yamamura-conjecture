# Deflating actual singular zeros in the highest harmonic band

Refs #1 (target, exploration), #202, #355, #385, #396, #401, #435. Extend the leading trace obstruction in #401 across its excluded zeros. This independent paper route produces a 59-adic hard tower and short exact character tests. It does not rule out all hard degrees.

Let p be odd, n=s² odd, e≥1 and (p−1)p^e≤n<p^(e+1). Put A=p^e F_n, H(X)=Σ_(i=1)^(p−1) X^i/i. A bar means reduction mod p. Write n=P d, P=p^a with a=v_p(n), so d is a p-coprime square, a even. Let
```
G_d=(X^d−1)/(X−1),  T=gcd(G_d, H̄/X),  C=G_d/T
```
with monic gcd. Let χ be the quadratic character of F_p. Neither T nor C has a root at 1, and both consist of nonidentity roots of odd order.

## 1. Exact complementary sign across arbitrary tame singularities

There is a nonzero B in F_p with
```
Res(C,H̄)= d·B²/T(1).
```
Indeed, as in #401, H̄=c X^((p−1)/2)(X−1)K(X+X⁻¹) for c≠0 over F_p; H̄/X is anti-reciprocal. The roots of C form an inversion- and Frobenius-stable collection. Their product is 1, their number is even, and the traces of the distinct inverse pairs make a Galois-stable set. Thus the contribution of K is a square in F_p, nonzero by deflation. The contribution of X−1 is C(1)=d/T(1). This proves the identity, in particular the unit sign χ(T(1)) for square d. It avoids any complementary resultant and applies to singular factors of arbitrary degrees and depths.

The sign also has an orbit description. Write deg T=2h and let ν be the number of its monic irreducible factors. For each inverse pair choose r and the unique square root y of r in the group of d-th roots, and let L be the product of y−y⁻¹ over the chosen representatives. Then L²=(−1)^h T(1). Frobenius acts on L by the parity of orientation reversals of pairs, which is the sign of its permutation of all roots of T, since pair permutations are even. Hence χ(T(1))=χ(−1)^h (−1)^ν. The formula includes T=1.

## 2. Actual local criterion and paired first digits

Let t be the prime-to-p Teichmüller lift of a root of T. Define v(t)=v_p(A(t)) and u(t)=p^(−v(t)) A(t) mod p. Sum v(t) over all roots of T, not just one per orbit, and set W=Σ v(t). Put U=∏ u(t) (the product descends to F_p). If p∤n, the discriminant valuation equals W−e(n−1), and its normalized unit sign is χ(T(1)U). This follows from the derivative-root product; the normalized leading value on complementary roots is H̄(t)^(p^e), whose product is unchanged in F_p. The positive square factor n and the even normalization exponent do not affect the square class.

More generally, suppose a>0 and each tame depth, including at identity t=1, is ≤ℓ+1, where ℓ=e−a. For any P-th root ζ, replacing t by tζ leaves the j≤ℓ strata with index p^(e−j)i unchanged. The j≥ℓ+1 strata are multiplied by differences of positive valuation, so A(tζ)−A(t) has valuation >ℓ+1. Every wild fiber has the same valuation and normalized unit as its tame representative. The identity fiber has P−1 derivative roots, giving even valuation and square normalized unit. Under this shallow hypothesis, the full valuation is a+P W+(P−1)v(1)−e(n−1) and the normalized unit sign is again χ(T(1)U). For arbitrary deep wild fibers the tame sign still isolates the complement, but use #396 for the additional full wild calculation; the shallow valuation formula is not asserted there.

Now put b=floor(n/p^(e−1))−p(p−1), 0≤b<p, α=t^(p^e), β=t^(p^(e−1)) and let L_b(X)=Σ_(i=1)^b X^i/i in F_p[X]. For a singular t, including identity, the first digit is
```
D(α)= H(α)/p + α^(p−1) L_b(β) + [e=1]  mod p.
```
The complete blocks at the p¹ stratum vanish because their factor H̄(β) vanishes; the final incomplete block is the L_b term. The p^e constant contributes only at e=1. In fact no odd square lies in the top band at e=1, since the largest preceding odd square is (p−2)² < (p−1)p. This formula still records the constant for general odd degrees.

With ℒ₂(X)=Σ_(i=1)^(p−1) X^i/i², pair the digits by
```
D(α)+α^p D(α⁻¹)
 = −ℒ₂(α)+α^(p−1)L_b(β)+α L_b(β⁻¹)+[e=1](1+α^p) mod p.
```
The lift identity H(α)+α^p H(α⁻¹) has coefficient 1/i+1/(p−i)=p/[i(p−i)]≡−p/i² mod p². Thus when the displayed right side is nonzero, at least one member of that inverse pair has exact depth one. This is an actual harmonic restriction on simultaneous deeper singularities, not a claim that one digit alone certifies the sign.

## 3. Actual 59-adic tower

Use p=59 and m=26535²=704106225, top band e=4 and b=6. The gcd of H̄/X with X^m−1 includes identity and has degree 9; its other roots are precisely
```
r = 4, 5, 12, 15, 16, 21, 45, 48
D = 3,36, 52, 43, 46, 54, 44, 40
```
All are split, so Frobenius does not shift lifts. The gcd coefficients (ascending) are [58,49,43,56,1,58,3,16,10,1]. The product of (1−r)D(r) is 10 mod 59, nonsquare. The first identity digit is 29. Therefore all n=m·59^(2j) have nonsquare discriminant over Q₅₉: the tame part stays m, the band becomes e=4+2j, the leading digits b=6 stay fixed, and ℓ=4, so every fiber is covered by the shallow comparison. The first j in the third dyadic quarter is 3, n=29699576310450015225. Infinitely many j are hard because log₂(59²) is irrational, so its multiples plus log₂(m) are dense modulo 1, and the hard quarter corresponds to the nonempty interval (log₂(3/2),log₂(7/4)). No claim about degrees outside this tower.

There are also infinitely many hard **unramified** odd squares certified by this same exact row. Let L₀=lcm_(1≤f≤57)(59^f−1); all nonzero roots of H̄ have order dividing L₀. Impose s≡26535 mod 118L₀ to retain oddness, p-coprimality and exactly the same tame gcd. Keep the leading prefix (58,6), so the split digits stay as displayed for all e≥2. Irrational rotation of e·log₂(59) gives infinitely many e when the entire (58,6) band cell lies strictly in a hard quarter (the cell ratio (58+7/59)/(58+6/59) is less than 7/6). For such e the square-root interval length grows as 59^(e/2) times a positive constant, hence contains members of the fixed progression. This is a constructive periodic family within those cells, not a uniform prime selector.

## Reproduction and limits

`node Yamamura/Research/check_highest_band_deflated_trace.js`. Independent Euclidean resultants for the deflated sign, direct p² evaluations versus the blocked formula, finite-dilogarithm inversion checks, and exact replay of the tower data. Lean 4.36/Mathlib now contains `Yamamura.Research.HighestBandDeflatedTrace`: kernel-reduced checks of the inverse table, the eight split first digits and their singularity, the identity digit, the nonsquare unit-product scan, and the numerical tower data. The reciprocal trace-square lemma, polynomial gcd bridge, orbit-sign formula, and wild-fibre comparison remain unformalized. Local verification: PASS Node certificate; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Continue with the paper-mathematics bridge before claiming a formal resultant theorem. For a prescribed degree, the top band is intrinsically sparse: its inequalities force p=⌈n^(1/(e+1))⌉, since (p−1)^(e+1)<(p−1)p^e. There is at most one candidate prime per exponent, and it need not satisfy the original inequalities. The global obligation is to select a successful prime/band for every hard square (or solve by other means), not an outcome of any fixed-prime family.

## Lean verification status

`Yamamura.Research.HighestBandDeflatedTrace` now compiles under Lean 4.36 and is kernel-checked: inverse table modulo 59², exact first digits of all eight nonidentity highest-band roots, and their harmonic singularity certificates. Registered as graph node `highest-band-deflated-input`. The deflated trace-square identity, finite-dilogarithm inversion defect, and unit-sign character bridges remain unformalized.
