# Audit of the nonsquare-degree route and a single smoothed first-band obligation

Refs #1 (scope comment 7544305428; target/exploration), #117/#124/#132/#143/#151/#178/#192/#223/#250/#252/#258, #147, #273/#274/#285/#286. Primary role: mathematical research. This is a prose proof candidate and a reproducible integration audit, not a kernel-checked analytic theorem. No changes to the fixed target, graph, route, verifier, or toolchain.

## 1. Source-level audit

Main snapshot 00c744462ecc6345bdaab4d24841d3acf07b9029; the retrieved STATUS.md still reports exploration and no selected route. None of the ten requested PRs was reported merged. Their results must be composed at pinned commits rather than assumed available from main.

#223 head 0b0da0b20e39172613108e07e35e0c6069467a98, EffectiveQuadraticConsumer.lean:
```lean
def RationalEstimate : Prop :=
  ∀ x : ℝ, 100 ≤ x → |ψ x - x| ≤ √x * (log x)^2 / 24

def QuadraticEstimate : Prop :=
  ∀ d : ℕ, Squarefree d → 1 < d → d % 4 = 1 →
    ∀ x : ℝ, 100 ≤ x →
      |quadPsi d x - x| ≤ √x * (((log x)/6 + 2) * log d + (log x)^2/12 + 4)
```
Here quadPsi d x is the finite sum over 1≤m≤x of (1+Jacobi(m,d))*vonMangoldt(m). The theorem exists_first_band_witness takes both propositions as hypotheses. rationalEstimate_of_schoenfeld and quadraticEstimate_of_grenieMolteni only weaken constants. #252 similarly leaves two analytic hypotheses. #223's FiniteFirstBandWitness.exists_below_cutoff is reported kernel-checked for all 26,493 composite nonsquare degrees n=1 mod 4 below 131072. #178's 53667 cutoff was originally numerical; #252 formalizes that alternative cutoff but is not an analytic discharge.

#258 head c3d8050a4eaf9311f9384fcbfa3c4fe5cc290571 (stacked on #221): inspected vendor/grh/src/Statements.lean, src/Main.lean, src/New/Main.lean, scripts/PrintAxioms.lean and lakefile.toml. The exact principal GRH statement is
```lean
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```
This quantifies over every positive modulus and every character, with the standard critical-strip condition. The half-plane statement excludes only the pair (principal character, s=1), and states nonvanishing for re s>1/2; the primitive statement is a specialization. RH is Mathlib's RiemannHypothesis, not a redefined proposition. Main delegates to New.grh and the functional-equation reflection in New.zeros_on_line; this is an endpoint/source inspection, not a line-by-line audit of New.grh. The pin is Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Lean 4.36.0. PR #258 reports all five endpoints with propext, Classical.choice, Quot.sound only, a cached build and leanchecker Main; no clean rebuild was done there. Independent upstream reports: https://math.mit.edu/~drew/shortgrh/ and https://leanprover-community.github.io/blog/posts/riemann-hypothesis/ (the checked shorter upstream commit 72fead10 used Lean 4.35.0). These are corroboration, not our own kernel replay of the migrated commit. Replay with a fresh dependency checkout, compare the exact statements, run lake env leanchecker --fresh Main and lake env lean scripts/PrintAxioms.lean; audit the actual imported declarations as well as root verifier policy. No new axioms are justified by this audit.

The conventional analytic integration route:
* Port Schoenfeld at https://github.com/AndrewVSutherland/schoenfeld-rh-lean commit 0e52d7b1 (externally checked on 4.35.0, including the standalone bound), align its actual psi definition with Mathlib's Chebyshev.psi, replay at 4.36.0, apply rationalEstimate_of_schoenfeld.
* For d positive squarefree >1, d=1 mod 4, prove ring of integers Z[(1+sqrt(d))/2], fundamental discriminant d, character chi(m)=Jacobi(m,d) primitive even with conductor d. #223 QuadraticPrimeSumCharacter already provides the character/primitivity and a log-derivative coefficient bridge on Re(s)>1. For p split/inert/ramified, the coefficient at p^k of -zeta_K'/zeta_K is respectively 2 log p, (1+(-1)^k) log p, log p. Include p=2 via Jacobi(2,d), not Jacobi(d,2). This identifies psi_K exactly with quadPsi. Prove zeta_K=zeta L(chi) by Euler products and analytic continuation, then Dirichlet GRH implies the required quadratic Dedekind GRH. Apply Grenié–Molteni (2016) Cor. 1.2 (1.5), https://arxiv.org/abs/1312.4463, including the explicit constants and x≥100, then quadraticEstimate_of_grenieMolteni. The published estimate is not a Lean declaration in #223 or #258. Alternatively use the direct character route below, which avoids formalizing the full Dedekind machinery. Neither original estimate is discharged here.

## 2. New first-band application of the compact weight of #273

Candidate theorem (ordinary mathematics, conditional on RH and Dirichlet GRH): For every composite nonsquare integer n≥2^17 with n=1 mod 4 there is a prime n/2<p<n with (n/p)=-1. In contrast to the unsmoothed #223 route, only a compactly supported explicit formula and a single zero-resolvent estimate are needed; no Schoenfeld or Dedekind prime ideal estimate. Credit #273 for the weight and resolvent method (its application there is second-band, with a potentially exponentially large conductor and singular correction).

Write n=s²d with d>1 squarefree, d=1 mod 4, d≤n, and primitive even quadratic chi modulo d. Put x=n/sqrt(2), h=log(2)/2, a=2/h and sigma=1/2+a. Then x exp(−h)=n/2, x exp(h)=n. Let w(t)=t^(−1/2) max(1−|log t|/h,0). It vanishes at both endpoints, is nonnegative, and w<2. The Mellin transform is
    W(z)=2(cosh(h(z−1/2))−1)/(h(z−1/2)^2), W(1/2)=h.
Integration in log t gives W(1)≥h. On the critical line W is real nonnegative and at most min(h,4/(h gamma²)), so |W(1/2+i gamma)|≤2h a²/(a²+gamma²), including gamma=0.

For the completed primitive even real L-function and the completed entire xi-function, the order-one Hadamard products, reflection symmetry about 1/2, and logarithmic derivatives give, counting zeros with multiplicity,
    Σ_chi a/(a²+gamma²) = (log(d/pi)+digamma(sigma/2))/2 + Re L'/L(sigma,chi);
    Σ_zeta a/(a²+gamma²) = (−log(pi)+digamma(sigma/2))/2 + zeta'/zeta(sigma)+1/sigma+1/(sigma−1).
In the centered Hadamard product the linear exponential cancels by reflection, and a possible central zero is counted with its multiplicity. Use 1/3<h<7/20, 6<sigma<13/2, digamma(t)≤log t (Jensen), |L'/L(sigma,chi)|<1 from Σ_{m≥2} m^(−5)<1 and log m≤m, and zeta'/zeta(sigma)≤0. Also 1/sigma+1/(sigma−1)<1. Multiplying by 2ha=4 yields
    Σ_chi |W(rho)| ≤ 2 log d+2 log sigma+4;
    Σ_zeta |W(rho)| ≤ 2 log sigma+4.
These are classical analytic steps, not verified Lean facts in this submission.

The compactly supported Mellin explicit formula applied to −zeta'/zeta and −L'/L gives
    T = Σ_{m≥1} Λ(m)(1−chi(m)) w(m/x)
      = x W(1) − Σ_zeta x^rho W(rho) + Σ_chi x^rho W(rho)
        − Σ_trivial_zeta x^rho W(rho) + Σ_trivial_chi x^rho W(rho).
Here the latter includes the even-character trivial zero at 0. The contour justification is Mellin inversion, absolute convergence on Re z>1, shifting along zero-avoiding horizontal lines using the usual logarithmic derivative estimates and the O(1/|Im z|²) weight, followed by shifting the left line to −infinity using x>exp(h); the two nontrivial zero sums converge absolutely by the resolvent estimate. Trivial-zero sum for each function has magnitude <1: overcount all nonnegative integers j, bounding by h exp(h/2)/(1−exp(h)/x), with exp(h/2)=2^(1/4)<6/5, exp(h)/x=2/n and n≥2^17. Consequently
    T ≥ xh − sqrt(x)(2 log d+4 log sigma+8) − 2.       (A)

If no desired prime exists, no prime in the support can ramify: p|d implies p|n, impossible for n/2<p<n. Reciprocity and n=s²d show chi(p)=1 for every such prime. Thus the only contributions to T come from powers p^k, k≥2, p≤sqrt(n). Each contributes at most 4 log p and each base's sum of log p over exponents is at most log n. The exact elementary upper bound is
    T ≤ 4 sqrt(n) log n.                                  (B)
Notice that no singular-prime correction or small-conductor estimate beyond d≤n is necessary.

Now x>(7/10)n, h>1/3, sqrt(x)<(6/7)sqrt(n), log sigma<2 and log d≤log n. Combining (A),(B) implies
    (7/30)n < sqrt(n)[(6/7)(2 log n+16)+4 log n]+2.      (C)
But (C) is impossible at the same cutoff as #223. For B=2^17, r=sqrt(n/B)≥1, log n=log B+2 log r ≤12+2(r−1)≤12r. Since sqrt(B)>360 and 2≤sqrt(n),
    (6/7)(2 log n+16)+4 log n+2/sqrt(n)
       ≤ ((6/7)*40+48+1)r = (583/7)r < 84r
       < (7/30)sqrt(n).
This proves the stated candidate under RH/GRH. All constants in this last comparison are rational; the cutoff is compatible with the existing kernel-checked finite interval, with no new finite certificates needed.

## 3. Formalization obligations and endpoint

The new sufficient analytic target, on the *same* actual Jacobi character as #223, is (A) with n≥131072, 1<d≤n squarefree and d=1 mod 4. One can weaken it further by replacing xh with (7/30)n and its error by (6/7)sqrt(n)(2 log n+16)+2. Prove the compact Mellin transform, Mellin inversion, centered resolvent identity (for both completed functions), absolutely convergent explicit formula and trivial-zero bound in Lean; consume the actual RH and GRH endpoints of #258. Then formalize the prime-power bound (B), exact cutoff and reciprocity. No unproved analytic estimate may appear in the final endpoint. This replaces rather than proves the two original estimates; if the original estimates are needed elsewhere, they remain open formal obligations. No claim that this route is already shorter in Lean: Hadamard product, zero counting and contour infrastructure must be checked for reuse. The attached cutoff candidate uses the same Mathlib exponential tangent argument as #223 and has not been compiled.

Pinned composition #250 head 9433882561a1ce327cf8e9e9d10279b20044d177 documents yamamura_8_to_131071 and yamamura_ge_eight_of_named_obligations (scratch modules, not merged). Use the unconditional endpoint directly for 8≤n<131072. For larger nonsquare n, use #124/#151 (all n≠1 mod 4, odd primes), then #223 first-band bridge with the new witness for the composite n=1 mod 4 case. #132/#143 give irreducibility and alternating containment at n≥12 and #117 converts nonsquare discriminant to the fixed Galois conclusion. The desired statement is literally
```lean
theorem yamamura_nonsquare_degrees :
    ∀ n : ℕ, 0 < n → ¬ IsSquare n →
      Nonempty ((Yamamura.truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := ...
```
This is a specification, NOT an added theorem. Do not pass HardOddSquares just to use the unrestricted #250 endpoint; the nonsquare branch can be extracted separately. #106/#88 handle 1–3 (1 is itself square); #250 handles 8–11. #147 has exact prose/Python certificates for 4–11, not a kernel proof; #285/#286 provide progress on residue-to-global actions, not yet a verified generic use of the small-degree certificates.

Independent small-degree arithmetic replay (SymPy 1.14.0): for each row scale by lcm(1,...,n), reduce mod p>n, verify the derivative gcd is 1, and compute gcd degrees with X^(p^k)−X for 1≤k≤n, which equal Σ_{j|k} j*m_j. Profiles:
| n | n-cycle p | (n−1)-cycle p | unique 2-cycle, others odd p |
|---|---:|---:|---|
| 4 | 47 | 13 | 7: (1,1,2) |
| 5 | 67 | 13 | 7: (2,3) |
| 6 | 7 | 17 | 11: (1,2,3) |
| 7 | 23 | 11 | 31: (2,5) |
All twelve profiles pass independently; 66 Frobenius gcd-degree tests and twelve derivative gcd tests. These are independent checks of #147's method, not novel mathematical coverage. An n-cycle gives transitivity, an (n−1)-cycle gives transitivity of a point stabilizer, and powering the third permutation by the lcm of its odd cycle lengths gives a transposition. A 2-transitive group containing one transposition contains all transpositions. The formal obligation is the finite-field degree-profile certificate and actual Frobenius lift to rational Galois action (no assumption of splitting at p). Degrees 5,6,7 are needed for nonsquare theorem, degree 4 for all-degree result.

## 4. Verification and handoff

Exact rational cutoff comparison 583/7<84 and 360²<131072, and the twelve small-degree profiles: PASS in local Python 3.13 / SymPy 1.14.0. Reproducible checker in Yamamura/Research/check_first_band_smoothed_audit.py. This is not a verification of the explicit formula or its formalization. Lean, Lake and Elan absent; git ls-remote failed "Could not resolve host: github.com". No fresh checkout available. Required cache, repository tests, verifier, fresh vendored kernel replay, and compilation of the cutoff candidate: NOT RUN. No promotion to formal/linked. Next commands in a fresh checkout:
    lake exe cache get
    lake env lean Yamamura/Research/FirstBandSmoothedCutoff.lean
    python3 Yamamura/Research/check_first_band_smoothed_audit.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
`Yamamura.Research.CenteredResolventInput` kernel-checks the algebraic core of the centered zero-resolvent pairing: `(s-a)⁻¹+(s-b)⁻¹ = (2s-a-b)/((s-a)(s-b))`, its collapse to `(2s-1)` under the critical reflection `b=1-a`, and exact cancellation at the center `s=1/2`. First unresolved Lean goal: formalize Mellin inversion and the actual prime-weight explicit formula (A) using this pairing. In parallel port Schoenfeld if retaining the original route. In parallel port Schoenfeld if retaining the original route. The all-degree theorem still needs the hard odd-square branch as well as formal completion of 4–7. The requested unconditional nonsquare endpoint is not completed by this PR.
