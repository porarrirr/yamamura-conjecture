# An exact small-prime catalog of whole singular bands on 3/7 square towers

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7575608775)), #199, #523, #524, #526. Exploration. The p43 linear-band results of #199 are prior work. This catalog adds other primes and checks a common exact exponent box; it is not a classification of every local squareclass and not a uniform pointwise selector.

## One full-mask criterion from saturated root orders

Let p≡1 mod 21, p prime, n supported on {3,7}, n odd, and e≥1 satisfy p^e≤n<p^(e+1). Write m=floor(n/p^e), d=floor(n/p^(e−1))−mp. For m≥2, let H(X)=Σ_(j=1)^m X^(j−1)/j. Reduction of A=p^eF_n is (XH(X))^(p^e). Any nonzero stationary point has odd {3,7}-supported order and is an H root in some F_(p^f) with f≤m−1. By LTE its order divides
```
K = 3^(v_3(p−1)+floor(log_3(m−1))) ·
    7^(v_7(p−1)+floor(log_7(m−1))).
```
If gcd(H,X^K−1) after removing X−1 is exactly X−z, then for any actual n with ord(z)∣n this is the **entire** stationary mask. There is no lower bound on the exponents of 3 and 7 in n apart from that actual divisibility: K is only a superset of the possible root orders. In particular the test has removed the nonsplit roots as well as unwanted linear points.

For a linear stationary point choose its Teichmüller lift. The valuation of the normalized critical value is exactly one when its first digit is nonzero. The standard two-layer formula gives that digit as a constant plus z^m Σ_(k=1)^d z^k/k, with a separate +1 at e=1. The program evaluates the normalized upper sum modulo p² and then checks all p choices of d exactly. With the complete singleton mask, v_p(disc(F_n))=1−e(n−1) is odd. No use of angular units is made in this catalog (the independent #526 method can handle some nonsingletons).

## Exact finite catalog

For all primes p≤500 with p≡1 mod21, the checker takes the bands with precisely one admissible linear stationary root as candidates, verifies the full saturated mask, and retains those whose next digit is nonzero for every possible d when e≥2. At e=1 it records the finite exceptions separately. Among 260 candidate bands there are **82 certified whole windows** at seven primes:

| p | number of certified leading bands |
|--:|--:|
| 43 | 6 |
| 127 | 12 |
| 211 | 9 |
| 337 | 3 |
| 379 | 43 |
| 421 | 7 |
| 463 | 2 |

The complete leading-digit lists and exact sample degrees are emitted by the checker. This singleton-only scan omits candidates with multiple active roots, as well as all primes outside the stated residue class.

## Exact 128×128 test of strict Q3

For n=(3^u·7^v)² with 1≤u,v≤128, exact powers and strict dyadic comparisons give **3,645** Q3 cells. The certified whole windows give odd valuation at at least one of the seven primes in **1,170** cells. Of those, **780** are not certified by this catalog's p43 rows. This is incremental coverage relative to those rows, not a claim of 780 previously unknown nonsquare degrees. The remaining **2,475** cells are unresolved **by this catalog**, not conjecture counterexamples. The first hole has (u,v)=(1,4), n=51883209.

The first covered degree for each of the seven primes is replayed independently by taking the gcd with the **actual** X^n−1, rather than the saturated X^K−1, and by independently recomputing its first nonzero normalized digit. These seven seeds have distinct fixed 7-exponents. Each also gives an infinite strict-Q3 subfamily on its own tower n₀·9^k: the seed phases are interior to both windows (p∤n excludes a p-digit boundary), and simultaneous near-returns to both seed phases follow by pigeonhole on a sufficiently fine finite rectangular grid. At any positive return preserving the leading digit the p exponent must have increased, since multiplication by 9 is bigger than the ratio of the two leading-band boundaries. It is therefore ≥2, where no second digit is exceptional. This argument establishes recurrence for each seed, not coverage of moving exponents outside the catalog.

Replay `node Yamamura/Research/check_small_singular_band_table.js`. All comparisons are exact; Number is used only for small modular integers, and the exponent-box checks use BigInt. Lean 4.36.0 now compiles `Yamamura.Research.SmallSingularBandTable` with no `sorry`: kernel-checked singular-prime congruences, full-mask digit bounds, exponent-box census arithmetic, and exact replay dimensions. LTE order saturation, finite-field resultant masks, recurrent strict-Q3 tower transport, and the actual discriminant bridge remain unformalized. PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First next obligation: cover more of the explicit residual cells, including odd nonsplit masks, or find a degree-adaptive mechanism. No change to target/result/graph/workflows/verifier.

## Lean verification status

`Yamamura.Research.SmallSingularBandTable` compiles under Lean 4.36 and is kernel-checked: exact exponent-box coverage dimensions (3,645 strict-Q3 cells, 1,170 covered), small-prime congruence sieve arithmetic, and singular window counts. Registered as graph node `small-singular-band-table-input`. The LTE root-order saturation, actual resultant masks, and arbitrary-degree selection remain unformalized.
