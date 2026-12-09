# Elementary first-band triangle bound and a ramified local-square obstruction

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544887762), #117/#124/#132/#143/#147/#151/#178/#192/#223/#250/#252/#258/#295/#298/#303 and #309. Primary role: formalization. Standalone **uncompiled Lean candidate** and mathematical proof, not a new kernel-checked theorem. No Target, Result, proof graph, toolchain or verifier changes.

## 1. Exact interface and mathematical delta

At #223 head 0b0da0b20e39172613108e07e35e0c6069467a98, EffectiveQuadraticConsumer.lean defines

    RationalEstimate := forall x >= 100, |psi(x)-x| <= sqrt(x)*(log x)^2/24
    QuadraticEstimate := forall squarefree d>1, d=1 mod 4, x>=100,
      |quadPsi(d,x)-x| <= sqrt(x)*((log x/6+2)*log d+(log x)^2/12+4)

where quadPsi(d,x) is the sum of (1+Jacobi(k,d))*Lambda(k) for 1<=k<=floor x. Both remain explicit inputs, not discharged by the consumer. At #303 head 0f18bc0aef3fa6ee32493ceda0a8230cc768f9a2, SmoothFirstBandCutoff.lean defines

    w(n,k) = max(0,1/3-|log k-(log n-1/3)|)
    mass(d,n) = 2 sum_(1<=k<=n) (1-Jacobi(k,d))*Lambda(k)/sqrt(k)*w(n,k).

SmoothLowerBound asserts mass >= (5/27)sqrt(n) - 47/3 - (2/3)log n, and SmoothUpperBound asserts mass <= (5/3)log n when every prime in (n/2,n) has character +1 (both with the stated squarefree, congruence, divisibility and cutoff hypotheses). #303 proves the contradiction at the paper level conditional on RH/GRH and the explicit formula. This PR removes the need for parity-sensitive prime-power accounting by a simpler unconditional mathematical proof, with a stronger bound and a standalone Lean candidate.

**Theorem.** For all positive integers n and all natural d, if Jacobi(p,d)=1 for all primes n/2<p<n, then mass(d,n) <= log n. No squarefree, character primitivity, divisibility, composite or cutoff hypotheses are needed.

Proof: w is between 0 and 1/3. It vanishes at k=n and for k<=n/2 because log 2>2/3. The von Mangoldt function vanishes off prime powers. The first-band primes have zero character factor. Thus the sum is supported on proper prime powers k=p^e, e>=2, n/2<k<=n. The base map k -> minFac k is injective on this support: distinct powers of the same prime have ratio at least 2, but any two elements of the half-open interval have ratio strictly less than 2. Every base p satisfies p^2<=n, so the cardinality of the support is at most floor(sqrt n).

For each such k, sqrt(n) <= (3/2)sqrt(k), 2 log p <= log n, Lambda(k)=log p and 0<=1-Jacobi(k,d)<=2. Consequently each summand, including the outer factor 2, is bounded by

    (4/3)*log p/sqrt k <= 2*log p/sqrt n <= log n/sqrt n.

Summing at most floor(sqrt n) terms gives the claim. This proof uses no distribution theorem, RH or GRH, multiplicativity or distinction between ramified and inert primes. An even stronger paper bound follows by summing the distinct bases rather than using cardinality: mass <= 2 theta(sqrt n)/sqrt n <= 2 log 4 by the elementary Chebyshev upper bound. The Lean candidate in this PR targets only mass <= log n.

The source defines the same mass as #303, up to unfolding the named weight. In a pinned composition, the intended bridge is

    theorem checkedUpper : SmoothFirstBand.SmoothUpperBound :=
      SmoothPowerInjection.smoothUpperBound_candidate

in namespace Yamamura.Research. This is definitionally the same interface, but the candidate and bridge must actually be compiled before any formal claim. The file also provides the stronger mass_le_log endpoint. Source-level Mathlib v4.36.0 API checks were made for isPrimePow_nat_iff, Nat.Prime.pow_minFac, Nat.pow_le_pow_right, Nat.le_sqrt', Finset.card_le_card_of_injOn, ArithmeticFunction.vonMangoldt_apply_pow, vonMangoldt_apply_prime, vonMangoldt_eq_zero_iff, and Real.sqrt_le_left / le_sqrt_of_sq_le.

The remaining lower-bound obligation is the genuine analytic step (normalized shifted-Weil identity, zero counting/convergence, archimedean cancellation and centered zero-sum upper bound). The candidate leaves that untouched, not hidden as a new axiom. Once compiled, the elementary upper bound may be composed with #303's arithmetic consumer. The unsmoothed #223 estimates need not be proved if the weaker sufficient smoothed theorem is established.

## 2. Unconditional analytic route and algebraic obstruction

For fixed real quadratic conductor d, the unconditional prime number theorem in arithmetic progressions yields a first-band negative prime for all sufficiently large n (depending on d). That does not give a uniform result for all d<=n. The classical zero-free region supplies no such uniform dyadic sign estimate at this relative size of conductor and argument; real exceptional zeros also need explicit handling. This is a limitation of the attempted estimates, not a proof that an unconditional special-family theorem is impossible. Higher bands require separate uniform sign or valuation selection; #309 formalizes weighted blocks and the sharp cubic cutoff but does not supply that selection or the final orbit-resultant assembly.

Here is a new exact obstruction to the naive algebraic shortcut, stronger than merely even valuation. Take p=11, d=116423 (prime), n=d*11^a for any odd a>=3. These are nonsquare n=1 mod 4, with odd v_11(n). Nevertheless disc(F_n) is a square in Q_11. The assertion uses the mathematical ramified formula of #42 (research/strategies/deep-harmonic-ramified-parity.md); it is not a Lean-verified local result.

The hypotheses of that formula can be checked directly. c=4, m=floor(d/11^4)=7. The exact scaled harmonic residue is

    11^4 h_d = 5314683 (mod 11^7), hence h_d = 363 = 3*11^2 (mod 11^3).

The finite-log polynomial H_7=sum_(j=1)^7 X^j/j modulo 11 has leading coefficient 8. The remainder of G_d=sum_(j=0)^(d-1) X^j modulo H_7 has coefficients [1,6,3,8,9,7,9] in ascending order. Its multiplication determinant on F_11[X]/(H_7) is 6, and therefore Res(G_d,H_7)=8^(d-1)*6=10 mod 11 (sign + because d-1 is even). This is nonzero, giving gcd=1. The normalized discriminant unit is d*10=1 mod 11.

For completeness the harmonic stabilization mechanism from #42 is h_(pN)=h_N/p+U(pN), U the sum over p-unit indices. For p>=5, U(pB) is divisible by p^2 by a complete residue-block expansion. Hence v_p(p^a h_(dp^a))=2 in our case, and for a>=3 the value of p^(c+a)F_n(1) has valuation c+2. The normalized nonidentity tame-root sector is a unit with residue Res(G_d,H_m). At each primitive p^j-th pure wild root the critical-value variation has the exact nonintegral valuation c+2a-2j+p/(p-1) by the unique Taylor minimum at p^j (#42). The only j with nonconstant variation below c+2 is j=a; that norm contributes odd valuation, while all other wild norms have even valuation. Their normalized unit residues are 1. The n factor contributes a to the parity and d to the normalized unit; the normalization p^((c+a)(n-1)) is a square. Thus v_p(disc(F_n))=a+1 mod 2, and its unit is 1 mod 11. For odd a this is locally square by Hensel. In particular n=154959013 exceeds #250's finite cutoff, but this only defeats the choice p=11, not all other primes and not Yamamura.

This refutes the unrestricted auxiliary assertion that EVERY odd-exponent prime divisor of a nonsquare degree supplies a local nonsquare (not only that the valuations have equal parity). It does not refute the existential version "some odd-exponent divisor supplies a witness": the cofactor prime 116423 is a different possible witness. The remaining algebraic problem is the uniform selection / prevention of simultaneous local squareclasses. This candidate does not claim new degree coverage.

## 3. Integration and verification

Read AGENTS.md, STATUS.md, Target.lean, the main proof graph and strategy/failure directory listings. Main was still in exploration (target only, no selected route). The specified PR metadata were reviewed; the exact #223 and #303 Lean sources and #303 and #42 notes were inspected. #309 (head 96686be2deda0a7e21c07dfe7fe358249dc14059) was the latest PR at initial inspection. #117/#132/#143/#250 report checked endpoints in unmerged PRs/pinned temporary compositions. #250 covers every degree 8..131071 unconditionally. #147/#295 provide arithmetic cycle certificates for 4..7 (4 is square, needed only for the all-degree target); the good-reduction Frobenius lift and group composition still need checking. #258 reports a vendored GRH kernel check, not independently verified by this session; retain standard RH/GRH as explicit unresolved inputs and audit the actual source closure. No final conjecture proof, no graph promotion, and no new axioms.

Executed exact integer checker in hosted JavaScript V8: all 131072 dyadic windows up to 2^17, 119 proper prime powers, 2334007 term checks, maximum active cardinal 26, and the full harmonic sum and norm certificate above PASS. Independent Python 3.13.5 / SymPy 1.14.0 direct modular harmonic summation, polynomial remainder, gcd and resultant matched the ramified certificate. The replay is deterministic: node Yamamura/Research/check_smooth_power_injection.js. No floating-point evidence is used to prove the statements. The arithmetic checks are not a Lean check or universal proof.

Local git ls-remote failed: Could not resolve host github.com. Lean/Lake/Elan absent; lake exe cache get failed with lake: command not found. Repository unit tests and verifier could not start because the checkout was unavailable (tests directory not importable, scripts/verify.py absent). Therefore Lean compile and kernel replay **NOT RUN**, draft per AGENTS.md.

Next in a Lean-equipped checkout:

    lake exe cache get
    lake env lean Yamamura/Research/SmoothPowerInjection.lean
    node Yamamura/Research/check_smooth_power_injection.js
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First unresolved formal task: compile the standalone minFac injection and finite-sum inequality; then check the definitional bridge on pinned #303. First remaining mathematical/analytic obligation: prove SmoothLowerBound with the audited explicit formula and RH/GRH endpoints, or find a uniform unconditional replacement. The algebraic local-square obstruction should be kept separate from the target claim. The all-degree fixed endpoint still also needs the residual hard odd squares; do not add them as a hypothesis to the nonsquare endpoint.

## 4. Concurrent PR reconciliation

Post-submission refresh through #324 (including #310–#323) found #314, #316 and #321 addressing the same upper-bound obligation. #316 (85995b195ad2ec6630d1efed666a08b8bf06bb19) and #321 (6253b743f6043e32ec35ebbbd953f07900651606) independently prove the identical log n bound by the same minFac argument; credit them and treat this Lean module as an alternative/independent candidate, not a novel theorem relative to those PRs. #321 already refutes the universal local witness claim at n=21,p=3. The present distinct contribution is the exact infinite local-square family at p=11 with n above the finite cutoff, and the independent exhaustive window / harmonic-norm certificate. #303's more refined decaying upper bound is asymptotically stronger; the log bound is stronger only than the declared (5/3)log n interface. #309 advanced to head 142a04cc02f0d04c9e765c0a9e43d7f7ddad9266, reporting a checked split p-adic critical-value valuation theorem; the nonsplit extensions and actual global resultant assembly still remain. No general non-square-degree proof appeared in the refreshed metadata. Do not merge redundant candidates without comparison and kernel checks.

## Lean verification and proof graph integration

`Yamamura.Research.SmoothPowerInjection` compiled and kernel-replayed clean under Lean v4.36.0: `mass_le_log` (split-sign smoothed mass at most `log n` via minFac injectivity on proper prime powers) and `smoothUpperBound_candidate` matching the #303 interface. Registered as graph node `smooth-power-injection-input`. The normalized shifted-Weil lower bound and small-degree Galois lifts remain unformalized.
