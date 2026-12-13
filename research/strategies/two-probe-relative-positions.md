# Track two probes across the actual relative positions

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7664036002), #623, #663, #796, #864, #867, #868. This is the two-label imaginary-quadratic case: an additional factor-free rejection test and a stronger conditional common-divisor floor. It is not a proof for every q.

## Input and two raw sign columns

Take a prescribed prime q≡7 mod8, n=q² strictly in the third dyadic quartile, M its largest power of 2, L=lcm(1,…,n), and A=LF_n. Let E=Q(τ), τ=√−q, η=(−1+τ)/2 and project the actual order-q and order-q² values to E, giving a,b with rational norms R,S. Both norms are positive and odd and prime to q, and W=RS is the rational discriminant squareclass. Write u=L/M, v=L/q² and ℓ=7 if (3/q)=1, ℓ=3 otherwise.

The actual dyadic residues of a,b at both places over 2 are ℓu and 5u (mod 8), by the Gaussian-period and relative-fibre computations in #864, keeping the odd scalar as in #867. In particular R≡S≡1 mod8. At q both have quadratic unit sign (v/q). Let π generate an odd power of one of the dyadic primes (odd class number, as in #864), so Nπ=2^h with h odd. For τ and π, the respective odd-place products away from q are found by reciprocity, or by pairing the two 2-adic Hilbert symbols with Nπ=2^h and Nτ=q. Denote signs by ordered pairs (π,τ). The raw signs are
~~~text
a: ((2/(ℓu)), −(v/q)(−1/u)),    b: (−(2/u), (v/q)(−1/u)).
~~~
For the τ column, the extra minus on a is because ℓ≡3 mod4, and the ramified-place sign is (v/q) in each layer. These are the same ramified signs as #868; the π column is extra. For the Hilbert reciprocity formulas see [Milne, Class Field Theory](https://www.jmilne.org/math/CourseNotes/CFT.pdf).

## Remove internal pairs and read the positions without factoring

For x in the integral quadratic basis, let ct(x) be its ordinary positive coordinate gcd. Set c_a=ct(a), c_b=ct(b), α=a/c_a, β=b/c_b, r=Nα, s=Nβ. Every inert ideal and every shared depth at conjugate split labels has been removed; in each primitive layer, positive valuations over any rational p occur at at most one label and are all at split primes. The norms of removed parts are the squares c_a²,c_b². In the chosen basis put
~~~text
D₀ = ct(α β̄),       D₁ = ct(α β),       D = gcd(r,s) = D₀D₁ .
~~~
If a common p occurs at the same label in α and β, the conjugation in D₀ balances the two labels at their minimum depth. If they occur at opposite labels the balancing occurs in D₁. This is the oriented content computation of #663, now used with two probe columns. D₀,D₁ are coprime.

Let g_a,g_b be the sign pairs after removal, obtained by multiplying the raw sign pair by ((2/c),(q/c)) at the corresponding c. This is valid at inert sites by the residue norm; at split support the product of the two label symbols is also the absolute norm character. At an aligned lower label, write α=x+yη. For D_i>1, y is a unit mod D_i (otherwise p would divide x and y). The map to Z/D_i sends η to −x/y. Thus the two Jacobi values
~~~text
P_i = (π(−x/y)/D_i),      T_i = (τ(−x/y)/D_i)
~~~
are computed by ordinary modular arithmetic and Jacobi evaluation, even when D_i is not squarefree. For D_i=1 all values mean +1. Here π(·),τ(·) refer to the integral linear expressions in η, with τ=2η+1. No factorization of the resultants or of the D_i is used in this test once α,β,π are supplied.

**Two-probe alignment.** If W is square, the necessary equations are
~~~text
g_a = (P₀P₁, T₀T₁),
g_b = (P₀P₁ (2/D₁), T₀T₁ (q/D₁)).
~~~
In fact under the square hypothesis, subtracting the pointwise minimum of the rational depths leaves only even depths. In the opposite position upper symbols at the chosen lower label change by the rational norm character; in the same position they do not. The tests are exact: if the first vector fails, some p has odd valuation in r/D, and if the second fails one does in s/D. These two quotients are coprime, so either failure proves an actual odd valuation in W. Passing the test need not imply square.

## Stronger floor from the two sign differences

Under a square hypothesis, r/D and s/D are odd squares; thus D≡1 mod8. Multiply the two sign vectors: let their ratio (equivalently product) be (A,B)=g_a g_b. The equations force A=(2/D₁), B=(q/D₁). All support here is split in E, so (q/D₁)=(−1/D₁). Consequently **both** D₀ and D₁ have the same residue, determined completely by the two differences:
~~~text
(A,B)      (+,+)    (−,−)    (−,+)    (+,−)
D₀,D₁ mod8   1        3        5        7
~~~
In particular the τ-column alone can have zero discrepancy and the dyadic column can still force two nonempty positions (residue 5). In terms of the actual internal contents,
~~~text
A=(2/(5ℓ)) (2/(c_a c_b)),       B=−(q/(c_a c_b)).
~~~
This exposes which internal products could erase the added difference; it does not assume those products absent.

When (A,B)≠(+,+), there is an odd-depth p in each residue group. Every such p is common to both layers. With f=ord_q(p) odd, the no-jump lemma #623 gives ord_{q²}(p)=f and p^f divides that D_i. Thus p^f=1+2kn with k≥1 and k≠1 mod3 (p=3 cannot contact these primitive roots). Odd f implies p≡p^f mod8. If there are three or more odd-depth rational primes, their product of costs exceeds every bound below. If exactly two, there is one in each position and their k-values are distinct because distinct prime powers cannot be equal. The two smallest allowed k-values in each residue class give:

| D₀,D₁ mod8 | least k-pair | necessary D floor |
|---|---|---|
| 3 | 5,9 | (10n+1)(18n+1) |
| 5 | 2,6 | (4n+1)(12n+1) |
| 7 | 3,11 | (6n+1)(22n+1) |

The third row recovers the ramified opposite-position bound. The first row is stronger than that bound, and the middle row also applies when the two ramified signs agree. These are floors on a hypothetical square, not estimates from above of the actual D. They continue to apply with arbitrary internal split/inert depths, after their exact contents are stripped.

Even when the adjusted two-layer difference (A,B) is trivial, **any one nontrivial adjusted probe sign forces D≥16n+1** under W square. Indeed at least one p has odd depth in D. Two such primes already cost at least (4n+1)². With exactly one, D≡1 mod8 gives p≡1 mod8, so k≡0 mod4; k=4 is excluded by k≠1 mod3. This extends #868's nonzero residual-word cutoff to the case where both ramified words are silent and only a dyadic word sees the residual support.

## Controls and limitation

At actual q=7, n=49, the two contents are 1 and D₀=D₁=1. The ramified test fails, while the dyadic test passes. Conversely there is an integer constant deformation, retaining every nonconstant harmonic coefficient, at which the ramified test **passes both equations** and the dyadic test detects a lower odd valuation. Take F̃=1430963003+Σ X^j/j. The projected raw residues mod 8 are still 1 and 7, and both raw mod-7 residues are 6. Exact content is (1732051147,1), with D₀=D₁=1. On removal, π signs are (−,+) between layers and both τ signs are +. The detected discrepancy is genuine: p=278814803 divides R exactly once and misses S, with lower η residue 18277041 and π a nonresidue. Independent exact cyclotomic resultants reproduce both projected norms. This is a deformation of the constant, not new degree coverage or a counterexample to Yamamura.

The two-probe contrast persists for infinitely many such constants. For variable C, write the projection coordinates as (a₀(C),a₁(C)), (b₀(C),b₁(C)); their integral polynomial degrees are (3,2) and (21,20). Let R(C),S(C) be their quadratic norms. The three rational resultants Res(a₀,a₁), Res(b₀,b₁), Res(R,S) are nonzero: modulo 97, with degrees preserved, their residues are 20,13,42 respectively. For each fixed integer C the corresponding coordinate gcds and rational norm gcd divide these resultant integers by the determinant Bézout identity. Therefore in the progression of 1430963003 modulo the absolute product of the three resultants times p², all three gcds are unchanged, and the local witness at p=278814803 is unchanged. This concerns a family of integer constant deformations, not an infinite family of new target degrees.

An independent algebraic check of the two-position class 5 uses α=(15+4η)(13+28η) and β=(15+4η)conj(13+28η) in Q(√−7). Then D₀=197, D₁=1373, both 5 mod8; the π words differ and the τ words agree, with equal norms. This control is not claimed to be a harmonic projection or to satisfy the raw Q3 signs. It confirms why agreement of a single probe is not a veto against the second one.

Lean checks the parity transport, residue determination and arithmetic floors; the number-field and Hilbert transport are written mathematics. For the exact controls:
~~~sh
python3 Yamamura/Research/check_two_probe_relative_positions.py
lake env lean Yamamura/Research/TwoProbeRelativePositions.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py --report /tmp/two-probe-imports.json
~~~
Unresolved: prove at least one mismatch or an independent witness for each prescribed q, including the both-silent adjusted case, and extend beyond this imaginary quadratic sector.
