# Complete two-digit local squareclasses at 17 and 97

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7632975184)), #33, #40, #512, #569, #572, #630, #631, #671. Exploration; no target, Result, proof graph, route or verifier change.

**Results.** For every odd-square degree N, the actual rational discriminant has even 17-adic valuation, but can have a nonsquare 17-adic unit. At 97 the exact odd-valuation locus, for N=s²>=97, is the union of:
* highest base-97 digit 74, with D/3 dividing s, where D is the odd part of 97^45−1;
* highest base-97 digit 84, with 9507 dividing s.

The 97-adic valuation is even in all other cases, including the odd squares below 97. The checker determines the remaining angular sign in **every** case at both primes, including arbitrary ramification. No more than two leading p-adic-scale digits of N, the height-one versus higher distinction, and the exponent of the tame part in finite fields are required. This is an all-degree classification of two local coordinates, not a proof that either coordinate is a witness for every odd square.

## Why the second leading digit suffices

Write N=m p^a, with m prime-to-p and both m and N squares, so a is even; let h=floor(log_p N). Put s0=floor(N/p^(h−1)) for h>=1, and b=floor(s0/p), t=s0−bp. The leading band polynomial is H_b(X)=sum_(j=1)^b X^(j−1)/j. If alpha is an m-th root of unity, the reduction of p^h F_N(alpha) equals W H_b(W) for W=alpha^(p^h). A nonidentity singular root is therefore an odd-order nonidentity root of H_b in the residue field, with order dividing m.

For any such root W, choose its Teichmüller lift against the monic integer lift of its irreducible residue polynomial. Put z=W^(1/p) (in the odd torsion group, not a choice of an arbitrary algebraic p-th root). At precision p² the normalized critical value is exactly
```
  sum_(k=1)^(bp+t) (p/k) z^k  +  [h=1] p .
```
Indeed only indices divisible by p^(h−1) survive. The sum uses p/k = 1/(k/p) when p divides k, and otherwise p times an integral unit. This identity is valid whether the degree is ramified or not. The table of all odd-order singular factors is:

| p | b | residue degree | multiplicity in H_b | exact order |
| ---: | ---: | ---: | ---: | ---: |
| 17 | 7 | 2 | 1 | 9 |
| 17 | 11 | 6 | 1 | 19341 |
| 17 | 12 | 6 | 1 | 921 |
| 97 | 74 | 45 | 1 | odd part D of 97^45−1 |
| 97 | 84 | 3 | 1 | 28521 |
| 97 | 96 | 2 | 1 | 49 |

The code checks every band factorization by multiplication and Rabin irreducibility tests. For each irreducible it checks odd-order eligibility by an exact power test on the odd part of p^f−1. The six exact orders are certified by proper prime-divisor tests, with the factorization for D included. In particular D has 3-adic exponent three, and every other prime divisor occurs once. In **all 342** choices of (prime, band, t) above, the displayed prefixed value is nonzero modulo p², with and without the scalar p. Thus every singular nonidentity center has depth exactly one. This exact arithmetic does not assume statistical independence of the next digits.

## Wild factors at arbitrary height

Let beta have primitive p^k order with 1<=k<=a and tau=beta−1, v_p(tau)=1/(p^(k−1)(p−1)). For a nonidentity tame alpha, expand F_N(alpha(1+T)). Its derivative in T has integral coefficients because F_N'=sum_(j=0)^(N−1) X^j and alpha is integral. The normalized j-th Taylor coefficient has valuation at least h−v_p(j). If v_p(j)<a this lower bound is at least one; if v_p(j)>=a, the coefficient is integral (j<=N) and v_p(tau^j)>=p/(p−1)>1. Hence the wild variation in p^h F_N is strictly deeper than one. Each center has depth zero or one by the table, so the ratio of every wild lift to its center is a principal unit. On taking products and norms, the nonidentity tame product gives the same squareclass as for its p^a-fold repetition, since p^a is odd. This argument does not use an unproved all-depth stability assumption.

For the pure wild part about alpha=1 scale by p^a instead. The j-th Taylor coefficient is p^a binom(N,j)/j. For j with r=v_p(j)<=a, its bound a−r+max(0,a−r), together with the tau term, is strictly deeper than one (for r=a, j>=p^a). For r>a the bound is at least a−r and the tau contribution is >=p^(r−a+1)/(p−1)>r−a+1. The pure center p^a F_N(1) agrees with H_m mod p² for a>=2, since the unit denominator rows vanish mod p and the scalar p^a vanishes. The complete positive harmonic trees at p=17 and 97 contain respectively 3 and 74 indices, **none an odd square**. The former is {16,272,288}. Exhaustion is exact: a parent of nonpositive valuation has no positive child; full unit-denominator rows to precision p^T are evaluated by finite differences of their polynomial in the binomial basis, and the search ends with empty frontier rather than exhausted precision. In particular the pure center has valuation <=0. Its pure wild norm is a rational constant to an even power times a principal unit, hence a square. This independently recovers neutrality in this situation without relying on the general mixed-wild classification.

If d is the degree of the selected singular factor (or zero), the signed valuation at N>=p is exactly
```
  a + p^a (d - h(m-1)) + (p^a-1)(v_p(H_m)-a).
```
The first a is from the usual discriminant factor N; when a=0 the last term is absent. This gives the asserted parity for odd squares. All odd squares N<p have valuation zero in the exact controls. In the degree-84 band the order 28521=3²·3169 gives 9507 dividing s. The degree-45 band's order is D=3³ times distinct other primes, giving D/3 dividing s. The explicitly checked strict-Q3 degree `6789293459214561=82397169²` has exactly valuation 3 in its normalized 97-adic critical product, and the separate band-74 anchor in the replay has 189 decimal digits and normalized valuation 45. Both give actual odd valuations in the rational discriminant, not only nonsquare units.

## Exact angular sign

Let S_m=(X^m−1)/(X−1), D_0 the selected irreducible singular factor or 1, S_0=S_m/D_0, J=H_b/D_0. Their definitions use reductions modulo p. The angular part of the regular tame product before the deleted digits is, up to a square, exactly
```
  D_0(1) · Res(D_0,D_0') · Res(S_0,J).
```
At a root x of D_0, S_0(x)=m/[x(x−1)D_0'(x)]; the omitted product of x's is an odd-order root of unity and a square in the base residue field. The monomial factor W over the other roots is likewise a square, m is square, and −1 is square at both primes. This proves the displayed formula by resultants. Multiply by the residue norm of the deleted depth-one unit, computed in that root's residue field from the second digit. On each factor of J the checker evaluates S_m divided by D_0, not just S_m. It retains the leading coefficient of J to the degree of S_0; this coefficient cannot be omitted at the odd-degree 97-adic singular branches. The X−1 factor, when present in J, uses m/D_0(1).

For an independent replay, compute X^m−1 mod (X−1)D_0 J and divide that remainder by (X−1)D_0, with J normalized monic; an ordinary finite resultant of the lower-degree polynomials then computes the identical regular angle, including for the 189-digit degree. The code also independently checks 58 literal tame resultant values from original denominators, including the ramified singular N=2025·17² and the nonramified singular N=2025, and compares the exact valuation parity.

In fact the class is unchanged on multiplying any odd square N>=p by p²: the top two digits and m are unchanged. For h=1 a singular band is impossible on an actual odd square at either prime. At 17 the only odd square in the three relevant band intervals is 121, not divisible by 9; at 97 the order tests at bands 74 and 84 require divisors of s bigger than 97, and band 96 lies strictly between consecutive odd squares 95² and 97². Hence no actual h=1 shift affects the angular correction. Each of the six bands supplies explicit strict-Q3 nonsquare anchors in the replay, with extra angular controls of both signs, and each such anchored p² tower visits strict Q3 infinitely often by irrational rotation. More generally the two odd 97-adic bands have conditional logarithmic density in odd-square Q3 roots equal to
```
 [log(75/74)/(D/3) + log(85/84)/9507] / log(97).
```
Proof: in the logarithm of s, the p97 band and dyadic Q3 condition are two periodic intervals with periods log(97)/2 and log(2)/2. Fourier integration gives independent Haar averages by their irrational ratio. Harmonic sums over odd multiples of a fixed divisor are 1/(2d) times the logarithmic integral on an interval, with error O(1/left endpoint). The endpoints here lie in finitely many geometric sequences, so these errors sum to O(1) and do not affect logarithmic averages. This positive density is not pointwise coverage.

The independent anchor `small_prime_desert()` gives an actual **273-digit** strict-Q3 square degree with a 97-adic odd valuation, while its full discriminant is a local square at **every prime at most 41**. The 2,3,5 statements use #9 and #569; for the other ten primes the replay confirms no nonidentity tame singularity and calculates the full regular leading sign. Its only ramified cases in the latter panel are 11 and 31, where the complete harmonic trees are replayed to exclude a pure-wild contribution. This does not identify the least witness; it verifies that the new coordinate sees beyond this specific smaller panel.

## Verification and next gap

```sh
python3 Yamamura/Research/check_two_digit_local_square.py
python3 Yamamura/Research/check_two_digit_local_square.py --degree 6789293459214561 --prime 97
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Python 3.12.16, FLINT 0.9.0, SymPy 1.14.0. About 14.3 seconds and 61,864 KiB for the exact replay, including the six full band factorizations, second-digit rows, complete small harmonic trees, direct tame resultants and huge anchors. Eight tests and Lean/Mathlib 4.36 ordinary verifier PASS (4,202 jobs, both kernel replays and audit); the kernel checks the polynomial coefficient arithmetic for **all 51** two-digit p17 rows, including both constant variants, the three Teich steps, the Taylor index inequality and the small p97 odd-valuation anchor. The algebraic local-field and resultant linkage is written mathematics; the finite field factorizations and 97-adic digit tables are separate exact execution, not a Lean endpoint.

**First unresolved goal:** given an arbitrary prescribed odd-square degree in strict Q3, force a usable prime (or prove a global noncancellation statement). A finite two-prime classification does not address the degrees on which both local classes are square.
