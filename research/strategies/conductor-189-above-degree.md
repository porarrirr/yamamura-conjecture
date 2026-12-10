# A signed above-degree cut in the actual conductor 189

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7571212544)), #465/#479/#485/#494/#496/#500/#502. Mathematical research, exploration. The argument forces actual odd relative valuations at primes **above n**, not merely outside a fixed prime pool. It does not presume rationally even columns are harmless.

## 1. One fixed probe and its nonzero dyadic functional

Use the fields B (degree 12) and E (real cubic of conductor 63) of #502, the subgroup H={1,4,16} mod 63, and J=H·{1,8,55,62}. Set η=∑_(h∈J) ζ_63^h; its equation is η³−21η−28=0. Fix σ acting by 5 on the cubic periods (equivalently −5 on the real field). Then
```
2ση=η²−3η−14,       2σ⁻¹η=14+η−η².
```
These are exact cyclotomic identities, verified in the independent integer replay, not guesses from dyadic residues. Put γ=1+η and β=γ/σ⁻¹γ. Since N_E/Q γ=8, β has rational norm one and is a unit away from 2. Let Y=N_(K_189/E)(D F_n(ζ_189)), the actual conductor of #502, with D=lcm(1,…,n). Take a≥2, b≥1 and strict Q3 n=3^(2a)7^(2b).

Using the single dropped 3-layer of #502, the dyadic squareclass of Y is 1+4η: the surviving term is the trace of ζ_63^−1 from the primitive 189 term; the leading power of 2 on its exponent does not change this period. Terms independent of the place disappear under the even-degree norm. The unique even dyadic root of η³−21η−28 has η≡4 mod 8. Under σ rotation its η goes to 3 mod 4, so the valuations of γ at the three labels in order (preceding, even, following) are (1,0,2): the following has value at least 2, the preceding is odd-rooted and has value at least 1, and the rational norm gives sum exactly 3. Exactly the even label has dyadic Y square. The odd valuation of γ is on the preceding label and that of σ⁻¹γ on the even label. The dyadic Hilbert product of (Y,β) is therefore −1, by (5,2)_2=−1 and (5,u)_2=+1 for an odd unit u.

At real places Y is positive. At 3 and 7 the cubic E is totally ramified, and β has residue 1 because σ acts trivially on the residue field; at a good inert E place the ratio has square residue because σ acts by an odd-characteristic Frobenius power. At a prime split in E but not in B, the intermediate norm from B has residue degree 2 so gives even Y valuations. Thus the only relevant odd p are in H mod 63, and the local aggregate sign there is the product of the Legendre signs of β at the labels where v(Y) is odd.

## 2. Exact low-prime screening and high residual

At p≤n not dividing n, take e with p^e≤n<p^(e+1) and m=floor(n/p^e). After scaling the harmonic value by p^e its residue is X times H_m(X)=∑_(j=1)^m X^(j−1)/j, evaluated at ζ_189^(p^e). The only places that can contribute to Y parity lie among irreducible factors of gcd(Φ_189,H_m). The dropped scalar from D contributes even valuations in E since [K_189:E]=36. Frobenius by p^e leaves E labels unchanged for p∈H. For m=1 there is no station; hence the scan need only consider p≤n/2. When an active linear root has square β residue, it contributes +1 independent of its exact depth. Higher-degree hits cannot be dismissed by this linear test.

Exact complete scans give:

| n | candidates p in H mod 63 and p≤n/2 | stations of order 189 | aggregate odd sign through n |
| ---: | ---: | --- | --- |
| 1,750,329 | 5,765 | none | +1 |
| 26,040,609 | 70,735 | none | +1 |
| 234,365,481 | 557,219 | p=18,584,749, root 3,165,781, β residue 7,022,951 (square) | +1 |

Consequently for **each of these three actual real-silent degrees**, reciprocity forces an actual p>n, completely split in B, with negative aggregate odd symbol of (Y,β). This strengthens the radical-only bound of #502 for these controls. It is not the assertion that each degree in the family always has such a residual. As an additional control, n=466,948,881 has two stations in the scan: at 2269 the β symbol is positive, but at 71821 it is negative, and the latter is a unique complete stationary root of depth one, giving an ordinary below-degree rational nonsquare witness. The signed lower residual there is not +1.

At a forced above-degree p let ν be the number of its cubic labels where v(Y) is odd. Since Nβ=1, a negative aggregate sign rules out ν=0 and ν=3. If ν=2, two **distinct 189 labels** are genuinely odd, and their β signs differ. If ν=1, the rational 189 norm has odd valuation. Under a square hypothesis for the full discriminant, the ν=1 case forces an odd contribution from another conductor (including possibly an omitted pure conductor). Thus a rational square at any of these three n implies an actual above-degree internal or external collision at conductor 189. This is not a proof of rational nonsquareness: neither type of collision has yet been excluded.

A coarse, factorization-free sufficient bound is now isolated. Write P=N_E/Q Y and X for the product of all other actual rational factors. At a split, unramified prime dividing P, the integer e_2(Y)=Yσ(Y)+Yσ²(Y)+σ(Y)σ²(Y) vanishes modulo p exactly when at least two labels are zero modulo p. Hence every above-degree marked prime under the square hypothesis divides gcd(P,e_2(Y)X). In particular proving this single gcd is n-smooth would certify the sought rational nonsquare for a degree with the signed residual. The factorization-free gcd is only a cap: positive even depths may cause false positives. Neither smoothness nor an effective uniform cap bound is asserted here.

## Replay and limits

`python3 Yamamura/Research/check_189_above_degree.py` verifies the exact period identities and the first two scans; add `--wide` for the full third and fourth scans. Uses python-flint 0.9.0, only the fixed-degree polynomial Φ_189 (folded at X^189−1), with a sieve filtered to the three rational residue classes; the number-field identity for Y, and reciprocity bridge are paper arguments. The same beta already allows an [actual fully split marked cancelled pair](../failures/q3-189-marked-split-pair.md) below the degree. The above-degree restriction is therefore essential for any possible uniform rescue.

The local Hilbert-symbol convention is as in [Milne, Class Field Theory](https://www.jmilne.org/math/CourseNotes/CFT.pdf), the product formula for the norm residue symbol. Local finite residue and square-symbol data are verified independently and the marked-pair data are also kernel-checked in Lean 4.

## Exact internal cap removal at n=1,750,329

For this degree the **internal** gcd(P,e_2(Y)) is n-smooth. The exact replay
forms D (2,524,964 bits), then the 189 progression sums
`sum_{k≡a (mod 189),1≤k≤n} 1/k` by balanced rational summation. It embeds
the resulting cleared polynomial A in K_189. To keep memory bounded,
the first cubic norm uses the formula
`N(a+bz+cz²)=a³+b³w+c³w²−3abcw` for z³=w, then takes the
τ_3 and τ_7 quadratic norms in K_63. The remaining odd field is
E(t), t=ζ_9+ζ_9⁻¹ with t³−3t+1=0. The replay verifies the exact
change of basis there and uses the determinant of multiplication on
(1,t,t²) to get Y. The final E calculation gives the norm P and
the second symmetric coefficient; all added scalar factors have
prime divisors ≤n. It cross-checks the tower against independent
cyclotomic resultants modulo three primes and an exact direct
resultant on the small arithmetic control n=189.

At n=1,750,329 the scaled norm and second coefficient have
272,696,151 and 181,797,438 bits, respectively. Their gcd has
only 31 bits and **one gcd strip by D leaves 1**. Thus at this
degree no p>n can hit two different 189 cubic labels. Combined with
the signed above-degree certificate, this proves the **rational
conductor-189 norm P itself has odd valuation at some p>n**.
It is not just nontrivial relative to E. Under a square hypothesis
for the whole discriminant only an actual cross-conductor cancellation
at that same prime can remain; the complementary gcd with X is
not computed here. The other two degrees above still admit both
collision alternatives.

Reproduce with `python3 Yamamura/Research/check_189_exact_internal_cap.py`
(about four minutes in the development run); pass `189` for the
small direct-resultant control. The coefficient/norm/gcd replay is
exact integer arithmetic, not a Lean verification of this large instance.

## Lean verification status

`Yamamura.Research.Conductor189AboveDegree` compiles under Lean 4.36 and is kernel-checked: the exact symmetric cap criterion — with `xyz = 0` in a domain, `xy+xz+yz = 0` iff at least two labels vanish, the internal two-label collision cap input — marked pair character tables, station order certificates, and degree examples. Registered as graph node `conductor-189-above-degree-input`. Number-field norms, Hilbert reciprocity, and recurrence bridges remain written proofs.
