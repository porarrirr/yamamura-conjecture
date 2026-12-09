# Exact seventh 11-adic band for all odd square degrees

Refs #1 (exploration), #202, #355, #385, #396, #400. This completes the seventh-band leading zero cases, not a universal selector. The main new finite certificates are a 628-node identity tree and a 79-node weighted fifth-root tree. Neither contains an odd-square node; this is what removes the wild-depth obstruction in this band.

Write p=11, n=s² odd and 7·11^e≤n<8·11^e, e≥1. Set a=v_p(n), P=p^a, d=n/P=s₀², A=p^e F_n, and b=floor(n/p^(e−1))−77. Write c₁=v_p(A(1)). If 5|d, let t₃ be the Teichmüller lift of 3 and set c₃=v_p(A(t₃)), u₃=p^(−c₃)A(t₃) mod p; otherwise set (c₃,u₃)=(0,1). Set I=[665|d]. The actual valuation is
```
v_p(disc(F_n)) = a + P(c₃+3I) + (P−1)c₁ − e(n−1).
```
Its normalized unit sign is C(d)·χ(u₃ N_b^I), where χ is the quadratic character of F₁₁, C(d) is the tiny complementary resultant sign below, and
```
N_b = [9,6,3,5,7,9,3,9,9,10,8][b].
```
In particular the discriminant is a nonsquare over Q₁₁ iff c₃+I is odd or that unit sign is negative. At most 30 leading digits (identity) and 23 (split) are needed, with the actual constant included at small exponents.

## 1. The only active tame factors

In F₁₁, let B=X³+6X²+5X+6. Direct coefficient comparison gives 7H₇/X=(X+1)(X−3)(X−1)B. The roots have orders 2,5,1,665 respectively; B has no F₁₁ roots, and its order certificate checks the prime divisors 5,7,19 of 665. Thus among the nonidentity roots of X^d−1, the active factors are X−3 when 5|d and B when 665|d. The order-two factor never activates at odd d.

For the cubic let t be one Teichmüller root, x=t^(11^e), y=t^(11^(e−1)). At active degrees e≥2, the actual first normalized digit at t is
```
H₇(x)/11 + (1+x+⋯+x⁶) H₁₀(y) + x⁷ H_b(y) mod 11.
```
This is the denominator-stratum formula: indices with denominator valuation e contribute H₇; those with valuation e−1 form seven complete length-eleven blocks and one last incomplete block of length b. The constant is zero at precision two. Frobenius merely changes the choice of cubic representative. Taking the norm gives the listed nonzero N_b, hence exact valuation three for the whole cubic orbit. The code also independently evaluates all eleven digits by summing individual terms at indices divisible by 11, rather than using the block formula.

## 2. Exact prefix arithmetic at the identity and split root

For t of order o=1 or 5 and r its residue, use
```
S_t(N,k) = ∑_(1≤i≤N, 11∤i) t^i/i mod 11^k.
A(t) = 11^e + ∑_(0≤j≤min(e,k−1)) 11^j S_t(floor(n/11^(e−j)), k−j) mod 11^k.
```
Here t^(11^j)=t. To avoid enumerating large N, group i=r₀+11o·h with 1≤r₀≤11o, 11∤r₀. The numerator weight stays t^r₀, and the reciprocal expands as a geometric polynomial through h^(k−1) modulo 11^k. Sum its powers exactly using
```
S_j(M)=∑_(0≤h<M)h^j,
(j+1) S_j(M)=M^(j+1)−∑_(i<j) binom(j+1,i) S_i(M).
```
All divisions in the second line are exact integer divisions performed before reduction. The geometric expansion has p-adic error at least k term by term. Thus huge prefix intervals need no sampling or floating point.

At precision k≤e, only the k leading digits z=floor(n/11^(e−k+1)) matter, with the constant zero. Let the nonconstant prefix residue be
```
D_t(z,k)=∑_(0≤j<k) 11^j S_t(floor(z/11^(k−1−j)),k−j) mod 11^k.
```
At k=e+1 add the constant 11^e separately; for a larger k use the actual finite sum. Build the tree by starting at z=7 and keeping only children 11z+b with D_t=0. A child can vanish at precision k+1 only if the parent's residue at precision k vanishes, by the same stratum formula. The identity tree has 628 nonempty-prefix nodes, terminates at precision 30, and has three nodes at precision 29. The fifth-root tree has 79 nodes, terminates at precision 23, and has one node at precision 22. Neither contains an odd square. At small exponents where addition of the final constant might matter, the only odd-square children of an identity zero prefix at length e are 81 and 961, of actual depths 1 and 2, respectively. The only such split child is 81, split diagnostic depth 1 (inactive because 5∤81). Thus no extra actual depth occurs.

The identity tree independently reproduces the band-seven part of [Boyd's harmonic-number computation](https://doi.org/10.1080/10586458.1994.10504298): the other initial harmonic zero digits 3 and 10 give respectively 1 and 9 nodes, yielding 638 positive indices in total with v₁₁(H_n)>0, where H_n here denotes the ordinary harmonic number. The weighted 79-node tree instead uses t^i and does not follow from the ordinary harmonic result. The actual constant 11^e is always included in the local classifier.

## 3. Why ramification is shallow throughout this band

For a>0, a≥2 since n is square. Put ℓ=e−a; d is an odd square in the same band at exponent ℓ. At precision ℓ+1, z=d. The constant 11^e vanishes at that precision. No odd-square node in either tree means c₁≤ℓ and, when active, c₃≤ℓ. This is also true when ℓ+1 exceeds tree height by projection; ℓ≥1 since there is no odd square in [7,8). The cubic depth per root is one. For a wild root ζ of order dividing P and a tame root t, every denominator stratum j≤ℓ has identical powers at tζ and t; every later stratum in A(tζ)−A(t) has valuation >ℓ+1, since powers of ζ reduce to one. Thus all actual depths and normalized residues in every wild fiber agree with the tame values. This avoids use of the deepest wild expansion in #396. The nonidentity tame roots contribute P copies each, and the identity contributes P−1 copies. The latter multiplicity is even. Normalization and the initial discriminant factor n then give the asserted valuation and unit formulas.

## 4. Complementary sign in degree at most six

Let T be the product of active factors X−3 and B, R=(7H₇/X)/T, and C=G_d/T. Nonvanishing tame factors contribute χ(Res(C,H₇)); Frobenius does not change it. Its small-degree formula is
```
C(d) = χ(7^(deg C) · Res(R,G_d) · Res(R,T)
                  · Res(T,T') · Res(T,X−1)).
```
All resultants with T=1 are interpreted as 1. To see this, reverse the two factors in Res(C,T) and Res(C,R); signs cancel because deg T+deg R=6. Divide Res(R,G_d) by Res(R,T), and evaluate C(t)=G_d'(t)/T'(t) at roots of T. There G_d'(t)=d/[t(t−1)], and d is a nonzero square. The product of C's roots equals the inverse of the product of T's roots, giving a square after combining the other t factors. In a quadratic character a nonzero denominator has the same sign as its numerator. Finally compute G_d modulo R by doubling the geometric sum in O(log d) quotient steps.

## Reproduction and boundary

Run `node Yamamura/Research/check_eleven_seventh_singular.js`. Hosted V8 passed the complete prefix search, 264 independent individual-term split/identity calculations, eleven independent cubic digits, 65 Euclidean complementary resultants including the full cubic at d=665², and five hard degrees. For the hard square with s=36628655334117389713695523215 the split depth is 22 but the active cubic contributes three, so valuation is odd. At s=3575 (11-ramified) the split depth is two and the unit is negative; s=3619 is a locally square ramified hard control. The other large hard example attains identity depth 29; its unramified identity does not enter the derivative product.

Lean 4.36.0 now contains `Yamamura.Research.ElevenSeventhSingular`: kernel-reduced exact coefficient-list multiplication for the seventh-band factorization, nonzero cubic norm digits and their quadratic characters, sparse tree row-count totals and terminal depths, small hard-control arithmetic, and split-depth parity. The geometric block/power-sum recurrence, sparse tree certificates themselves (especially no odd-square nodes), complementary resultant construction, tame-depth and wild-copy bridge remain unformalized. Local verification: PASS hosted V8 exact replay (628 identity nodes, 79 weighted nodes, 264 independent split evaluations, 11 unblocked cubic digits, 65 Euclidean complementary resultants, 5 hard cases); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: kernel-check the geometric block/power-sum recurrence and sparse tree certificates (especially the no-odd-square nodes), then connect the tame depth and wild-copy bridge to the actual resultant. The unsolved global step is still selecting a witness for every prescribed hard degree.

## Lean verification status

`Yamamura.Research.ElevenSeventhSingular` now compiles under Lean 4.36 and is kernel-checked: exact seventh-band factorization coefficients in `F_11[X]`, nonzero cubic-orbit norm digits, and their exact quadratic characters. Registered as graph node `eleven-seventh-singular-input`. Power-sum/geometric block formulas, tree certificates, and resultant assembly remain unformalized.
