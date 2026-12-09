# Nonsquare degrees: independent interface audit and a shorter smooth first-band route

Refs #1 (target, exploration; [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544299161)), #117, #124, #132, #143, #147, #151, #178, #192, #223, #250, #252, #258, #273/#274/#276/#283. Primary role: mathematical research. No changes to the fixed Target, graph, route, toolchain, verifier, or vendor. Lean candidate is **unverified**, not an analytic discharge. All specified PRs were open at the time of inspection.

## 1. Exact outstanding propositions (source audit)

At #223 head 0b0da0b20e39172613108e07e35e0c6069467a98, in EffectiveQuadraticConsumer.lean, namespace Yamamura.Research.EffectiveQuadraticConsumer:

```lean
noncomputable def quadPsi (d : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Ioc 0 ⌊x⌋₊, (1 + (jacobiSym (k : ℤ) d : ℝ)) * ArithmeticFunction.vonMangoldt k

def RationalEstimate : Prop :=
  ∀ x : ℝ, 100 ≤ x → |ψ x - x| ≤ √x * (log x)^2 / 24

def QuadraticEstimate : Prop :=
  ∀ d : ℕ, Squarefree d → 1 < d → d % 4 = 1 →
    ∀ x : ℝ, 100 ≤ x →
      |quadPsi d x - x| ≤ √x * (((log x)/6 + 2) * log d + (log x)^2/12 + 4)
```

The consumer exists_first_band_witness takes BOTH estimates as ordinary theorem parameters and proves existence for composite nonsquare n congruent to 1 mod 4, n >= 131072, with p prime, n < 2*p, p < n, and not IsSquare (n : ZMod p). A clean axiom list does not discharge theorem parameters.

**Rational.** Exact external theorem at [Schoenfeld source](https://github.com/AndrewVSutherland/schoenfeld-rh-lean), commit 0e52d7b1:
```lean
theorem schoenfeld_strict_bound_iff_riemannHypothesis :
    (∀ x : ℝ, 73.2 ≤ x → |Chebyshev.psi x - x| <
      Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi)) ↔ RiemannHypothesis
```
The needed proof term after an audited 4.36 port is
`EffectiveQuadraticConsumer.rationalEstimate_of_schoenfeld
  (schoenfeld_strict_bound_iff_riemannHypothesis.mpr riemannHypothesis)`.
This is a recipe, not a compiled import. [Sutherland's independent verification](https://math.mit.edu/~drew/shortgrh/) includes a six-kernel comparison of the equivalence and a source-built composition with the compact GRH theorem, at Lean 4.35.0, Mathlib 56a00585. Port and recheck the actual 4.36 declaration; do not use a copied olean from the other toolchain.

**Quadratic.** [Grenié–Molteni, Math. Comp. 85 (2016), Cor. 1.2, equation (1.5)](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf), p. 3 of the author PDF, states under the zero hypothesis, for x >= 100,
`|psi_K(x)-x| <= sqrt(x)*((log(x)/(2*pi)+2)*log(Delta_K)+(log(x)^2/(8*pi)+2)*[K:Q])`.
Verified the formula and range against the rendered source page. #223's quadraticEstimate_of_grenieMolteni exactly consumes the specialization at degree two.

For squarefree d>1, d=1 mod 4, K=Q(sqrt d) has discriminant d and degree two. The character chi(k)=(k/d) is even, real and primitive, including chi(2)=(-1)^((d^2-1)/8); #223's QuadraticPrimeSumCharacter.jacobiCharacter and jacobiCharacter_isPrimitive provide the character (check evenness by supplementary reciprocity). In particular do not replace (k/d) by a Jacobi symbol with even denominator. The exact ideal von Mangoldt coefficient at m=p^a is:
- split p: 2 log p (two norm-p prime ideals);
- inert p: 2 log p if a even, zero if a odd (one norm-p^2 ideal);
- ramified p: log p (one norm-p ideal).
For other m the coefficient vanishes. In all cases it is (1+chi(m))*Lambda(m). Hence the ideal sum is exactly quadPsi, including powers of 2 and ramified primes, no asymptotic or missing Euler factor. The Euler products give zeta_K(s)=zeta(s)L(s,chi) on Re s>1; analytic continuation gives the product in the critical strip. The Dirichlet zero-free theorem then implies the quadratic Dedekind zero-free theorem (away from the pole); no all-number-field GRH is required. This is a mathematical proof of the specialization, not a Lean proof of the splitting classification or analytic continuation. #223's quadraticCoefficients_LSeries already identifies the logarithmic-derivative series, not the ideal factorization.

The required formal dependencies are: quadratic integral basis/discriminant; residue degrees and ramification incl. 2; absolute convergence and analytic continuation (or a direct character-side explicit formula); explicit zero-sum and truncation bounds in GM Theorem 1.1 and numerical inequalities for Cor. 1.2; sum transfer; consumer. A current external lead is [senamakel/abelian-erh](https://github.com/senamakel/abelian-erh), whose README reports an actual number-field ERH endpoint through a cyclotomic coefficient identity. This was not independently compiled, and its license and exact pin must be reviewed before importing. It does not establish GM's explicit constants. #252 also leaves explicit bounds as hypotheses.

## 2. #258 semantic and evidence audit

Pinned head c3d8050a4eaf9311f9384fcbfa3c4fe5cc290571. Read vendor/grh/src/Statements.lean, Main.lean, New/Main.lean, the terminal New.grh proof in New/Reduction/OneSidedBound.lean, PrintAxioms.lean, README and toolchain/Lake configuration. Main uses New.grh, New.zeros_on_line and New.zeta_zeros_on_line, not an extra GRH argument. The latter two use the functional equation to transport a zero to 1-s of the inverse character or the same zeta function. New.grh invokes the proved one-sided prime-remainder criterion; this terminal source reading is not a full proof-dependency audit of the ~300k code lines.

The first public theorem is exactly `riemannHypothesis : RiemannHypothesis`. At pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, NumberTheory/LSeries/RiemannZeta.lean defines riemannZeta := hurwitzZetaEven 0 and RiemannHypothesis as all zeros excluding -2,-4,... and s=1 lying on Re s=1/2. The vendored explicit RiemannZetaZerosOnLine matches this. The relevant Dirichlet declarations are exactly:
```lean
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```
Thus positive moduli (including 1) and all complex Dirichlet characters, not just real characters or bounded conductors. The exception in the half-plane is exactly the principal-character pole at 1; the critical-strip statement excludes boundary/trivial zeros, including zeros of imprimitive Euler factors on Re s=0. These are the standard statements required for our even primitive nonprincipal characters. No assertion about arbitrary Dedekind zeta functions is present. The full pinned Mathlib definition chain for DirichletCharacter.LFunction and the complete proof closure still require an independent replay/export audit.

The vendor and root use Lean 4.36.0 and the same Mathlib commit. Vendor is a separate Lake package and excluded from root verification in the stacked #221 base; root CI alone is not a GRH audit. #258 reports cache replay, leanchecker Main, and the standard three axioms for all five endpoints. It explicitly does not report a clean proof build. Query of pull_request workflow runs for that head returned no runs. External 4.35 audit of upstream 72fead10 by Sutherland is substantial evidence, NOT an audit of the migrated 4.36 head. Do not conflate these.

Required independent verification on the exact head:
```sh
cd vendor/grh
lake exe cache get
lake build
lake env leanchecker --fresh Main
lake env lean scripts/PrintAxioms.lean
```
Then export five theorems and compare the complete statement dependency closure with a Mathlib-only challenge, replay with independent kernels; verify no bypass axioms. If permitted run comparator with a clean source build in an actual sandbox. Record toolchain, commit, source hashes, axiom output and exit status. Compare the actual theorem types after elaboration, not just filenames. The separate package integration should be a maintenance PR, as AGENTS requests.

## 3. New mathematical candidate: direct first-band witness with no unsmoothed estimates

This applies the symmetric shifted-triangle idea of #273/#274/#276/#283 to the small-conductor first band, with a rational fixed width, an elementary gamma bound and a parity-aware prime-power bound. It avoids both unsmoothed estimates and any number-field API. Unlike second-band conductor problems, d<=n. Claim: under RH and Dirichlet GRH, for every composite n>=131072 with squarefree d>1, d=1 mod 4, d|n, there is a prime n/2<p<n with chi(p)=-1. In particular the squarefree kernel of any composite nonsquare n=1 mod 4 gives the required first-band witness. The only deep input below, besides the zero theorems, is the classical Weil explicit formula and the standard convergence justification; these are NOT yet formalized here.

Take b=1/3, t=log n-b, g0(v)=max(0,b-|v|), g(v)=g0(v-t)+g0(v+t). Use the Fourier convention H_f(z)=integral_R f(v)e^(izv) dv. H0(y)= (2 sin(by/2)/y)^2 >=0 for real y (continuous at 0); H_g(y)=2 cos(ty)H0(y), so |H_g(y)|<=2H0(y). Let Z_j(f) be the sum of H_f over nontrivial zero ordinates of zeta (j=0) or L(s,chi) (j=1), counted with multiplicity. RH/GRH give real ordinates. Compact support, continuity, piecewise linearity and Fourier decay O(1/(1+y^2)) make the zero sums absolutely convergent by the ordinary O(T log(qT)) zero count for each fixed conductor. Alternatively approximate the triangle by even smooth mollifications and take limits. This convergence argument requires formalization, not an assumed zero-count bound uniform in n.

For even primitive characters the Weil formula has the normalization
```
Z_j(f) = delta_j*(H_f(i/2)+H_f(-i/2))
         + f(0)*log(q_j/pi) + I(f)
         - 2*sum_{m>=2} Lambda(m)*chi_j(m)/sqrt(m)*f(log m),
I(f) = (1/(2*pi))*integral_R H_f(y)*Re digamma(1/4+i*y/2) dy.
```
Here q_0=1, chi_0=1, delta_0=1; q_1=d, chi_1=chi, delta_1=0. This is the standard completed-L formula with the gamma factor Gamma(s/2), the two poles of completed zeta, and the even test function. The same I occurs for both. For f=g0 no prime term survives since b<log 2, and f(0)=b. Write A=H0(i/2)=H0(-i/2). Thus
`Z_0(g0)+Z_1(g0)=2A+b log d-2b log pi+2I(g0)`.

The digamma representation on Re z>0 and Fourier inversion give
```
I(g0) = -gamma*b + integral_0^infty
  (b*exp(-v)-exp(-v/4)*g0(v/2))/(1-exp(-v)) dv.
```
For rigor, interchange the integral first with truncated v and then use the bound by min(b,v/2) and integrability of the Fourier/digamma product (or smooth mollification with dominated convergence). Since gamma>=0, replace exp(-v) by exp(-v/4). Now
`I(g0) <= integral exp(-v/4) min(b,v/2)/(1-exp(-v)) dv <= 4b+b+2=11/3`.
Indeed 1/(1-e^-v)<=1+1/v follows from e^v>=1+v; the first integral is <=4b, the 1/v part on [0,2b] is <=b, and on [2b,infty) is <=(1/2)*4=2. Also
`A=8(cosh(b/2)-1)>=b^2=1/9` by the cosh series, and `A<=b^2 exp(b/2)<= (1/9)*(6/5)<1/4` by the integral and exp(1/6)<=6/5. Dropping -2b log pi, we get
`|Z_0(g)-Z_1(g)| <= 2*(Z_0(g0)+Z_1(g0)) <= 47/3+(2/3)*log d`.

Subtract the formulas for f=g. Here g(0)=0; the archimedean terms cancel exactly. The positive-log prime weight is g0(log m-t), supported strictly in (n exp(-2/3),n) for nonzero values, a subinterval of (n/2,n), since log 2>2/3. The resulting identity is
```
P(d,n) = 2*sum_{m<=n} (1-chi(m))*Lambda(m)/sqrt(m)*g0(log m-t)
       = H_g(i/2)+H_g(-i/2) - (Z_0(g)-Z_1(g)).
```
The pole term is 4 cosh(t/2) A >= 2 exp(t/2)/9 >= (5/27)*sqrt n because exp(-1/6)>=5/6. Hence
`P(d,n) >= (5/27)*sqrt n - (47/3+(2/3)*log n)`.
This is precisely SmoothLowerBound in the companion Lean candidate.

Suppose there is no negative prime in (n/2,n). A prime in that open interval cannot divide composite n (and so cannot divide d). Therefore its character is +1. In P only ramified powers p^a (a>=2) and inert powers p^a with odd a>=3 can remain. For each p there is at most one power in the window: successive powers have ratio at least 2, and the window ratio is less than 2. Each weight g0 is at most b, 1/sqrt(m)<=exp(b)/sqrt(n), and 2b exp(b)<1 because exp(1/3)<3/2 (integrate 1/u over [1,3/2]). The ramified primes contribute <=log d/sqrt(n). The inert primes satisfy p<=n^(1/3); their log p sum is at most n^(1/3) log n/3 by simply counting integers, not by a prime theorem. Their coefficient 1-chi(p^a)=2. Thus
`P(d,n) <= log n/sqrt n + (2/3)*n^(-1/6)*log n <= (5/3)*log n`.
This is SmoothUpperBound. Combining the inequalities would force
`(5/27)*sqrt n <= 47/3+(7/3)*log n < 16+3 log n`.
For every n>=131072 the reverse strict inequality holds. At b0=131072, sqrt b0>360 and log b0<12, giving 16+3 log b0<52< (5/27)*360. For x>=b0 set r=exp((log x-log b0)/2)>=1. The tangent bound gives log x-log b0<=2(r-1), hence 16+3 log x <= (16+3 log b0)r < (5/27)*sqrt b0*r = (5/27)*sqrt x. No floating-point assumptions.

This proves the claimed witness at the mathematical explicit-formula level. It does not assert either of #223's pointwise estimates; instead it proves a weaker sufficient interval proposition. For n=s^2*d as in #223 squarefree_kernel, p does not divide n. By reciprocity and multiplication (n/p)=(d/p)=(p/d)=-1, so n is nonsquare in ZMod p. Reuse the final conversion in #223 exists_first_band_witness. The Lean file exposes the two *smoothed* proof obligations explicitly and attempts the cutoff/contradiction; the analytic and prime-power lemmas still need formal proofs. This is not an unconditional Lean result until those and the GRH source audit have been completed.

## 4. Integration and remaining small degrees

#117 proves the actual discriminant/odd-permutation bridge (including nonmonic scaling). #124/#151 provide discriminant sign and first-band witnesses, plus odd prime power degrees. #132 and #143 supply local factor degrees, irreducibility from two long primes, and alternating containment n>=12. #223 supplies every composite nonsquare relevant degree below 2^17, 26493 entries, and a *temporary* composed endpoint. #250 head 9433882561a1ce327cf8e9e9d10279b20044d177 has the exact source-pin table and the temporary composition theorem yamamura_8_to_131071, with no analytic arguments. It separately handles odd roots <=6001 and outside quarter 6. The requested PRs are not merged in main: this is integration work, not merely adding an import of existing modules.

The nonsquare-only final endpoint, with no hard-odd-square hypothesis, should dispatch:
- n>=131072: prime or mod4!=1 via #124/#151, otherwise use the smooth first-band witness (or the two original estimates); apply yamamura_large_of_nonsquare.
- 8<=n<131072: use #250 yamamura_8_to_131071.
- n=1 is square; n=2,3 from #106. n=4 is square, but still needed for all positive degrees.
- n=5,6,7: not covered by #250's formal composition. #147 head c4272d5a2ad7dd804f394d5bfa2791d9606c2046 supplies explicit modular cycle profiles (n-cycle / (n-1)-cycle / isolated transposition power): n=4 primes 47,13,7; n=5 primes 67,13,7; n=6 primes 7,17,11; n=7 primes 23,11,31. The last factor degrees are (1,1,2), (2,3), (1,2,3), (2,5) respectively. A transitive group with an (n-1)-cycle is 2-transitive; powering the last element by the odd lcm isolates the transposition. All conjugate transpositions generate S_n. #147 is a prose + arithmetic certificate, not a checked Frobenius lift. Required formal work: good-reduction Hensel/Frobenius lift, finite-field gcd-degree checker, group closure. Alternatively use specific local cycle/group lemmas.
- For the *all-degree* target there is still the separate HardOddSquares obligation (s>6001, odd, quarter 6). Do not hide it in a nonsquare endpoint.

Exact eventual declaration (not claimed proved):
```lean
theorem yamamura_nonsquare_degree {n : ℕ} (hn : 0 < n) (hns : ¬ IsSquare n) :
    Nonempty ((Yamamura.truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := ...
```
The final proof must have only these arguments and the allowed standard axioms; do not add a bound or a square-degree assumption. Keep Result.lean unchanged until there is a full target proof.

## Verification / handoff

This environment has no lean, lake or elan. git ls-remote https://github.com/porarrirr/yamamura-conjecture HEAD returned "Could not resolve host: github.com". Attempted standard commands failed before any repository check: lake exe cache get -> lake: command not found; python3 -m unittest discover -s tests -> Start directory is not importable: 'tests'; python3 scripts/verify.py -> no such file. There is no local checkout. The source candidate has NOT been compiled; no new kernel audit or graph promotion is claimed.

Independent local Python 3.13/SymPy floating-point sanity controls (not proof): direct prime-power sums for (n,d)=(131085,5), (131105,13), (196605,5) gave P=68.7261,68.3527,83.0840 versus lower bounds 43.5251,43.5301,58.3188. At the cutoff 16+3 log n=51.3505 vs (5/27)sqrt n=67.0442. Exact proof uses rational inequalities above, not these numerical observations.

First unresolved formal goal: build SmoothFirstBandCutoff.lean; then prove SmoothUpperBound using the von Mangoldt support, Jacobi multiplicativity, and one power per prime. Prove SmoothLowerBound from the exact shifted-Weil identity and the base zero-sum bound, with the audited 4.36 RH/GRH endpoints. Look for reusable explicit-formula/Hadamard/digamma infrastructure in [Schoenfeld](https://github.com/AndrewVSutherland/schoenfeld-rh-lean), [lls-grh](https://github.com/senamakel/lls-grh) and #258, checking actual signatures/pins/licensing rather than treating README claims as theorem imports.

Next commands in a Lean-equipped checkout:
```sh
lake exe cache get
lake env lean Yamamura/Research/SmoothFirstBandCutoff.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
The original two estimates remain open in this repository. The alternative removes their need at the mathematical reduction level, but has an explicit-formula formalization gap. The PR is a draft, no Target, Result, graph or verifier changes.
