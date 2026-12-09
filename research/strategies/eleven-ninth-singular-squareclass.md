# Exact ninth-band 11-adic square class at odd square degrees

Refs #1 (target, exploration), #202, #355, #371, #372, #385, #391, #392, #396. The result below classifies one band of one prime, including ramified degrees. It does not choose a prime for every odd square degree.

Let p=11 and n=s² be an odd square, with e≥1 and 9·11^e ≤ n < 10·11^e. Write a=v₁₁(n), P=11^a, d=n/P=s₀², s₀=s/11^(a/2). Put A=11^e F_n. Let χ be the quadratic character on nonzero elements of F₁₁ and G_d=(X^d−1)/(X−1).

Define
```
Q = X^6+9X^5+10X^4+5X^3+3X^2+5X+4
B(d) = χ(N_{F₁₁[X]/Q / F₁₁}(G_d(X)))
C(d) = B(d)                        if 5 | s₀
       B(d) χ(G_d(3) G_d(9))       otherwise.
```
The norm in B(d) can use d modulo 885780; its argument is never zero. When 5∤s₀, set D=0 and U=C(d). Otherwise let h_r=11^(-v_r) A(t_r) mod 11, where t_r is the Teichmüller lift of r=3,9 and v_r=v₁₁(A(t_r)). Set D=v₃+v₉ and U=C(d)χ(h₃h₉). For the nonconstant part,
```
v₁₁(disc(F_n)) = a + P·D − e(n−1).
disc(F_n) is a nonsquare over Q₁₁ iff D is odd or U=−1.
```
Both valuations and both unit digits in the active case are given by the finite prefix algorithm below. In particular v₃=1, and v₉ equals 2 exactly on next digit 6 or a unless the next two digits are 64 or a4, where v₉=3; outside the next digits 6 and a it equals 1. These tests use 'a' for digit ten, not the ramification exponent.

## Proof candidate

1. In F₁₁[X], H₉=X(X−3)(X−9)Q/9. The quotient by Q is a field and the order of X in it is exactly 885780, which is even. Verify irreducibility by gcd with X^(11^i)−X for i=1,2,3, then verify the order by prime divisors. The two linear roots have order five. Thus among roots of G_d, only the two linear roots can be singular, and exactly when 5|d. The leading reduction of A at a tame root t is H₉(t)^(11^e). Frobenius permutes the full set of roots of G_d and fixes the two split singular roots, so it leaves the complementary product unchanged.

2. For precision k≤e+1 take z=floor(n/11^(e−k+1)), the first k base-11 digits. Then
```
A(t_r) − 11^e = sum_{j=0}^{k−1} 11^j
         * sum_{1≤i≤floor(z/11^(k−1−j)), 11∤i} (t_r^i / i) mod 11^k.
```
Indeed nonzero strata have denominator index 11^(e−j)i, and t_r^(11^(e−j))=t_r. The constant 11^e is zero at k≤e. In the only active cases e≥3: if e=1 the interval has no odd square, and e=2 contains just 33², which is inactive. For k=4 and e=3 the constant 11^3 does **not** vanish. Therefore the precision-four table uses the displayed sum without the constant; for e=3 append +11³ at that precision. This adjustment must be tested separately; it can affect the result only if the precision-three base-11 prefix starts with 964 or 9a4. At e=3 the active root is only s=115 (degree 13225), prefix floor(13225/11)=1202, which equals 9a3, not 964 or 9a4; so no correction is needed for determining its valuation or unit. For e≥4 the constant vanishes at all four precisions used.

For each j the inner sum has zero complete periods of length 5·11^(k−j): split by blocks of length 11^(k−j), and their weights sum to 1+t_r+...+t_r^4=0. The normalized unit is the first nonzero residue divided by 11^(k−1). At r=3, no precision-two digit vanishes. At r=9, precision-two zero prefixes are 96,9a; precision-three zero prefixes are 964,9a4; no precision-four children vanish. For the direct checker, evaluation deliberately excludes the constant when constructing universal prefix tables; the true constant has just been accounted for.

3. Ramification does not change either unit or truncated depth at a tame root. Write ℓ=e−a≥0. Replace t by tζ with ζ a P-th root of unity. Every denominator stratum j≤ℓ is unchanged. Every remaining stratum contributes to A(tζ)−A(t) terms of valuation strictly greater than ℓ+1, since ζ≡1 modulo the maximal ideal. Thus values at nonsingular tame roots remain units with unchanged residue. When 5|s₀, ℓ≥3: for ℓ=0 the only odd square d is 9, for ℓ=1 there is none, and for ℓ=2 the only odd square is 33², excluded by 11∤s₀. Hence both singular depths ≤3 are also unchanged, with identical units. The root t=1 of X^d−1 contributes P−1 derivative roots, all nonsingular since H₉(1)=1 in F₁₁. Their product contributes a square character and valuation zero. Each root of G_d contributes P times.

4. The complementary product involves all roots of G_d if 5∤s₀. Reversing the resultant against the monic quadratic linear product and Q gives C(d); the monomial and 1/9 factors have square character. If 5|s₀, first remove (X−3)(X−9) from G_d. The Q term now requires removing Q(3)Q(9). The two linear factors evaluated on the complementary roots supply G_d'(3)G_d'(9)/(−(3−9)^2), since G_d'(r)=d/[r(r−1)] for r=3,9. The total correction has character χ(−Q(3)Q(9)·(3−1)(9−1))=χ(−32)=+1. Here d² and 3·9 have square character. The product of complementary roots also has square character because the omitted roots have order five. This proves C(d) in the singular case without counting two active roots as independent local signs.

5. Use disc(F_n)=(-1)^(n(n−1)/2) n Res(G_n,F_n), with the actual derivative roots as in [Cullinan–Gajek-Leonard](https://math.colgate.edu/~integers/z39/z39.pdf). The sign is positive because n is an odd square, n itself is a square, and the exponent of 11 from normalization is even. The discriminant valuation incorporates v₁₁(n)=a; dropping the square n affects neither local bit. The parity and residue criterion follows.

## Reproduction and limits

Run `node Yamamura/Research/check_eleven_ninth_singular.js`. Hosted V8 passed 66 prefix comparisons against direct denominator-by-denominator evaluation of the normalized nonconstant part, 81 independent Euclidean resultants for the complement, and ten degree controls. In the third dyadic quarter n=13225=115² gives tame depth sum three and n=1600225=1265² gives tame depth sum three with ramification; n=1575025=1255² gives a unit nonsquare with even valuation. n=1580049=1257² is a hard-quarter square-class positive control, i.e. this prime does not certify it.

The first formal obligation is the finite prefix tree and Q-order calculation; then connect the ramified comparison to the true discriminant. Lean 4.36.0 now contains `Yamamura.Research.ElevenNinthSingular`: kernel-reduced exact ninth-band endpoints for the ten degree controls, active-prefix unit-digit arithmetic, quadratic-character certificates at 11, and the parity form of the depth obstruction. The finite prefix tree, Q-order calculation, Euclidean resultant complement, ramified comparison, and true discriminant bridge remain unformalized. Local verification: PASS hosted V8 checker (66 direct prefix comparisons, 81 independent complementary resultants, 10 degree controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). Band seven can require deeper prefixes, and remains outside this PR. The full degree-adaptive witness problem remains open.

## Lean verification status

`Yamamura.Research.ElevenNinthSingular` now compiles under Lean 4.36 and is kernel-checked: exact ninth-band degree controls, active prefix unit digits, and quadratic character controls at 11 (`chi11_controls`). Registered as graph node `eleven-ninth-singular-input`. The finite prefix tree assembly, degree-six factor/order formality, and ramified specialization remain unformalized.
