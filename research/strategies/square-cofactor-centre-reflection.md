# Centered harmonic trees and nonsquare ramified towers at square cofactors

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7631567503)), #505, #512, #569, #630, #631. Mathematical research / exploration. This work concerns odd-square degrees and the actual constant-one polynomial. It does not select a prime for every degree.

## Separate the identity depth and the nonidentity angular product

For an odd prime p>=5 write H_j=sum_(i=1)^j 1/i, and U_p(x) for the contribution from p-unit denominators up to x. In this note m is positive, odd and coprime to p; the degree is N=m p^a, where a>=2 is even. Write b=floor(m/p^h), h=floor(log_p m), H_b(X)=sum_(j=1)^b X^(j-1)/j, and S_m(X)=sum_(i=0)^(m-1) X^i. Define
```
R(p,m)=Res(S_m,H_b) mod p,   u_a=v_p(p^a F_N(1)).
```
When R(p,m) is nonzero, the **actual full rational discriminant at square degree** has local class
```
[p^min(a,max(0,floor(u_a/2))) * R(p,m)] in Q_p*/Q_p*².
```
Here the F_p-unit is represented by any integer lift. For each nonidentity tame root and each associated wild lift, the normalized polynomial p^(h+a) F_N has the same reduction: its leading term is x H_b(x) with x the Frobenius permutation (the p^(h+a)-th power) of the tame root. The normalization removes even total degree N-1. Their unit product is R(p,m)^(p^a): all these values are units, and the extra monomial has product 1 since m is odd. Formula #512 supplies the pure factors, including the angular class 1 after stripping each p-power. Finally the constant n and sign from the discriminant formula
`disc(F_N)=(-1)^(N(N-1)/2) N Res(S_N,F_N)`
are squares for an odd-square N. No critical gcd lifting is needed in this regular tame sector.

### Four-digit identity transfer

Put S_j=sum_(r=1)^(p-1) r^(-j). Since S_2 and S_3 are zero modulo p, comparing r with p-r gives
```
p S_2 = -2 H_(p-1) (mod p³),   H_(p-1) = 0 (mod p²).
```
Expand each (pM+r)^(-1) to the quadratic term. The full row is then (2M+1) H_(p-1) modulo p³. Consequently
```
U_p(pm) = m² H_(p-1) (mod p³)
p^a F_N(1) = H_m + p^a + p m² H_(p-1) (mod p⁴).
```
Indeed each row has valuation at least two, so every weighted term p^i U_p(mp^i) with i>=2 vanishes modulo p⁴. The last formula applies even if H_m is not integral. In particular at all even a>=4, a center with v_p(H_m)=2 guarantees a single odd pure factor; depth three requires checking the indicated fourth digit. For a=2 the constant p² must be retained. At depths <=1 every pure factor is a square at every even a>=2, including a center that is already singular modulo p.

If an odd-square m of depth two is found and R(p,m) is a unit, this yields an odd **full** discriminant valuation for all even heights >=4. The searches below did not find such m. They instead find actual nonsquare units at depth one, where the identity vanishes in the leading reduction but contributes no parity or angular change.

## Exact outgoing rows and reflected tails

For 0<=r<=(p-1)/2 put r'=p-1-r. Pair j with p-j in the middle of the row:
```
H_(pM+r') - H_(pM+r)
 = p(2M+1) sum_(r<j<=(p-1)/2) 1/((pM+j)(p(M+1)-j)).
```
The right sum modulo p is H_r^(2)=sum_(j=1)^r 1/j², since the inverse-square sum of a whole nonzero block is zero and pairing divides by two. In particular if H_r^(2) is nonzero modulo p, the two reflected residues differ at **exactly** depth 1+v_p(2M+1). Both positive branches have the same first digit, but their depths need not agree. Example p=11,M=7,r=1 gives exact depth one, whereas taking M=5 delays the reflection difference by one. Both controls have inverse-square residue one.

For arbitrary precision T, pair the full row around z=p(M+1/2), w=j-p/2. The rational pair is
```
1/(z+w)+1/(z-w) = -2 sum_(ell>=0) z^(2ell+1) / w^(2ell+2).
```
Truncate before 2ell+1>=T. The polynomial R_T(M) approximates the full row mod p^T for every integer M, and satisfies R_T(-1-M)=-R_T(M) **exactly**. The unique polynomial B with B(0)=0 and B(M+1)-B(M)=R_T(M) is therefore even. Every integer value B(M) for M>=0 gives the full-row prefix `U_p(pM)` modulo p^T. This provides a direct centered-series construction without a p-adic L-function. Compare Boyd's even expansion as used in [Carofiglio, Cherubini and Gambini, §2.2](https://doi.org/10.1017/S0004972725100154); the even expansion itself is not a priority claim.

Computational details: applying the discrete antiderivative to any degree-k integral polynomial introduces denominators dividing (k+1)! (expand in the binomial basis and sum each binomial). Each original odd-k term has a factor p^k. Thus all antiderivative coefficients are p-integral and the coefficient of M^j has valuation >=max(0,j-1-floor(j/(p-1))), as k-floor((k+1)/(p-1)) is nondecreasing. The code solves the coefficient equations in descending order, padding by v_p(T!) to accommodate divisions by nonunits, then checks evenness and this lower bound. The outgoing residue tail uses a separate geometric expansion. A branch survives only if its parent is positive: the parent quotient by p has negative valuation otherwise and cannot cancel a p-unit row. The first digit bucket is exact because U_p(pM)=0 mod p, so only r with H_r equal to the negative parent quotient modulo p require higher precision. The C++ certificate is not a Lean traversal.

## Actual coverage and new nonsquare units

The early-digit checker takes every prime 5<=p<=65521 and every 1<=m<p³. It follows only positive branches but tests odd-square, p-free indices at every reachable node, without probabilistic pruning. There are 6,540 primes, 65,201 positive nodes, 6,552 nodes of valuation at least two (all indices), and 2,671 trees already extinct by the third level. Exactly 24 p-free odd squares are positive in this domain; all have **depth one**. These are not all odd-square indices for the other primes. The centered checker independently reproduces first-three-digit counts for all 93 primes 5<=p<=500 and checks 10,098 direct modular rows/reflections including nonunit triangular divisions. In separate bounded runs, at p=397 the first 358 digit levels have 71,462 positive nodes, 171 of depth at least two and only the depth-one odd square 361; at p=1381 the first 318 levels have 103,237 positive nodes and 52 of depth at least two, with no odd-square hit. Both frontiers are nonempty. The published total |J_397|=701533 is not inferred from the partial replay. At the omitted prime **1277**, precision 850 actually reaches extinction after digit level 530: 72,077 positive nodes, 64 of valuation at least two, none of valuation at least three, and **no odd squares**. This proves pure-wild neutrality there at every odd-square degree, with no cutoff on its size.

All 24 depth-one centers are independently checked from their actual denominators modulo p². For the regular product, split off X and the simple X-1 factor, put the rest in monic form, and evaluate (X^m-1)/(X-1) modulo that factor using binary powers. The removed X-1 contributes m, hence a square; normalization by the leading coefficient contributes an even exponent m-1. For 23 rows an independent ordinary full resultant comparison agrees; the remaining row m=707826025 is evaluated without making a polynomial of degree m. All 24 are tame-regular; 14 yield nonsquare units:

| p | m | exact unit mod p |
| ---: | ---: | ---: |
| 397 | 361 | 358 |
| 439 | 225 | 407 |
| 7129 | 9 | 2860 |
| 8231 | 1681 | 6771 |
| 10949 | 6889 | 7390 |
| 24061 | 19321 | 15364 |
| 29017 | 3721 | 25708 |
| 29021 | 1369 | 21875 |
| 30869 | 11025 | 8955 |
| 41953 | 32761 | 37953 |
| 47137 | 47089 | 6595 |
| 48197 | 33489 | 18001 |
| 59123 | 51529 | 24731 |
| 59441 | 707826025 | 19759 |

Each row is a full p-adic nonsquare witness for **every** N=m p^(2a), a>=1. Each tower contains infinitely many strict Q3 terms: log_2(p²) is irrational, so the fractional part of log_2 m + a log_2(p²) visits the interior between log_2(3/2) and log_2(7/4) infinitely often. Example (p,m)=(397,19²): H_m = 22232 mod 397², the exact tame unit is 358 (Euler symbol -1), and 56,896,849=(19*397)² is in Q3. Example (p,m)=(59441,26605²): the leading band is 11908, the exact tame unit is 19759 (Euler symbol -1), and the first Q3 height is a=6. These are certificates by a particular prime, not a claim that the degrees had no earlier certificate. Ten other positive centers give a square at their selected prime; the positivity test alone is not a witness selector.

## Reproduction

```sh
g++ -O3 -std=c++20 -fopenmp Yamamura/Research/check_harmonic_square_initial.cpp -o /tmp/yam_harm_initial
OMP_NUM_THREADS=3 /tmp/yam_harm_initial 65521
g++ -O3 -std=c++20 Yamamura/Research/check_square_centre_reflection.cpp -lgmpxx -lgmp -o /tmp/yam_centre
/tmp/yam_centre
/tmp/yam_centre 1277 850
/tmp/yam_centre 397 360
/tmp/yam_centre 1381 320
python3 Yamamura/Research/check_square_centre_towers.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

GCC 14.2.0 (early-digit sweep about 3 s), Python 3.12.16 with FLINT 0.9.0 and SymPy 1.14.0, Lean/Mathlib 4.36.0. Eight tests and ordinary verifier pass (4,202 jobs, both kernel replays/audit). Lean verifies the reflection, centered antiderivative on integers, quadratic inverse and row algebra, pure layer arithmetic, the harmonic residue at m=19²,p=397, Euler signs and one Q3 placement for all 14 towers. The local norm linkage is written mathematics and the large numerical products/searches are external.

**Remaining:** whether the odd-square center depth-two branch exists at any prime remains open here, and neither regularity nor a negative angular bit is forced for a given odd-square degree. In particular this does not establish a prime for every prescribed strict-Q3 degree.
