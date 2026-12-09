# First-band triangle: replace the prime-power bookkeeping by Chebyshev's bound

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544836349)), #117/#124/#132/#143/#147/#151/#178/#192/#223/#250/#252/#258/#295/#298/#303 and #309. Primary role: mathematical research; standalone Lean candidate. All named PRs were open at inspection. No fixed Target, Result, route, graph, vendor or verification changes. This is not an unconditional proof of nonsquare degrees.

## Exact new delta

Use the same mass as #303, with
`w(x,y)=max(0,1/3-|log y-(log x-1/3)|)`.
For arbitrary positive reals x,y, the following elementary, unconditional bound holds:
[
 w(x,y)/\\sqrt y \\le (2/5)/\\sqrt x.
]
Proof: if w=0, immediate. Otherwise put u=log x-log y, so
w=min(u,2/3-u) and 0<u<2/3. If u<=1/3 use w<=u, otherwise use w<=2/3-u. In either case w<= (2/5)(1-u/2).
The exponential tangent inequality exp(-u/2)>=1-u/2 gives
w<= (2/5)exp(-u/2)=(2/5)sqrt(y)/sqrt(x). This sharper normalized triangle bound is what permits discarding all fine prime-power bookkeeping.

Let n>=1 be a nonprime integer and let chi(k)=Jacobi(k,d), for any natural d. Suppose every prime n/2<p<n has chi(p)=1. In the mass
`P(d,n)=2 sum_{1<=k<=n} (1-chi(k)) Lambda(k) w(n,k)/sqrt(k)`,
all prime terms vanish: positive weight implies k>n exp(-2/3)>n/2 (log 2>2/3); k=n is not prime. For the remaining terms, 1-chi(k)<=2 and Lambda>=0. Thus
[
 P(d,n) \\le \\frac{8}{5\\sqrt n}\\sum_{k\\le n,\\ k\\text{ not prime}}\\Lambda(k)
 = \\frac{8}{5\\sqrt n}(\\psi(n)-\\theta(n)) \\le \\frac{16}{5}\\log n.
]
In Mathlib v4.36.0 the exact relevant declarations are [Chebyshev.psi_sub_theta_eq_sum_not_prime and Chebyshev.psi_sub_theta_le](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/Chebyshev.lean#L507-L534). Their source was read, not independently rebuilt. No Jacobi multiplicativity, squarefree assumption, ramified prime exception, splitting classification, or count of prime powers is required for this upper bound. This is a weaker numerical bound than #303's 5/3 log n, but has a much shorter dependency chain.

Keeping #303's explicit-formula lower bound as an **undischarged input**
`P(d,n) >= (5/27)sqrt(n) - (47/3 + (2/3)log n)`
would force
`(5/27)sqrt n <= 47/3 + (58/15)log n < 16 + 4 log n`.
At B=131072, sqrt B>360, log B<12, and 16+4*12=64< (5/27)*360. For x>=B put L0=log B and r=exp((log x-L0)/2)>=1. Then log x-L0<=2(r-1), so 16+4 log x <= (16+4L0)r < (5/27)sqrt B*r = (5/27)sqrt x. Hence contradiction at the **same** cutoff as #223/#250. No extension of finite certificates is needed.

Candidate module `Yamamura/Research/SmoothChebyshevUpper.lean` defines the identical mass (weight factored into a definition), proves the weight majorant and the unconditional upper bound as separate candidate declarations, and attempts the single-input consumer `exists_non_split`. Unlike #303's consumer it has no SmoothUpperBound premise. The only analytic input to this consumer is the displayed lower bound. The candidate still needs a Lean build, and the explicit formula needs a proof; the new consumer is NOT a proof from RH/GRH alone in Lean.

## Remaining analytical and algebraic obligations

#223's exact source propositions in EffectiveQuadraticConsumer:
```lean
def RationalEstimate : Prop :=
  ∀ x : ℝ, 100 ≤ x → |ψ x - x| ≤ √x * (log x)^2 / 24
def QuadraticEstimate : Prop :=
  ∀ d : ℕ, Squarefree d → 1 < d → d % 4 = 1 →
    ∀ x : ℝ, 100 ≤ x →
      |quadPsi d x - x| ≤ √x * (((log x)/6 + 2) * log d + (log x)^2/12 + 4)
```
Here quadPsi is the sum of (1+Jacobi(k,d))*Lambda(k) over positive k<=x. #295/#298/#303 audit these and the separate #258 vendor. The new route bypasses both unsmoothed estimates; it does not prove either. For the lower bound use #303's shifted-triangle Weil formula, including its gamma term, pole term and zero sum convergence. RH and Dirichlet GRH remain unaccepted in this work. #258 reports kernel replay of five endpoints, but no clean independent source replay here; its separate Lake package is excluded from the root verifier. Do not treat it as an integrated theorem.

Unconditional analytical obstacle: a real primitive character of conductor d<=n may have an exceptional real zero. A zero-free region alone does not supply the needed uniform signed first-band mass at x comparable to d. In the difference of ordinary and character prime sums an exceptional real zero actually contributes positively to the nonresidue main term; this observation does not bound the remaining zeros uniformly or prove the requisite interval theorem. Fixed-conductor PNT in AP cannot supply uniformity over growing d. No universal alternate multiband witness was established.

Algebraic sanity control: for n=21 and p=3, v_p(n)=1, but the actual integer critical resultant R=Res(L F_n,1+X+...+X^(n-1)) has v_3(R)=5 (R mod 3^6=243). Thus v_3(discr(F_n))=1+5-20*2=-34, even; the odd exponent of the degree does not alone guarantee odd discriminant valuation at that prime. At p=7, R mod 7=5, so v_7(discr)=-19, giving a different witness. This example does not rule out a universal existential ramified witness. It only refutes the naive per-prime parity rule. The general weighted ramified analysis in #309 does not yet assemble actual resultant valuations; avoid duplicating it.

Exact Python/SymPy checks used n=21,33,45,57,65,69,77,85,93,105,117,129,133,145 for the ramified parity sanity control. No counterexample to existential odd valuation among p|n was found in these 14 selected inputs, which is not proof and not exhaustive. #124/#151 already cover odd prime powers.

## Integration boundary

#117's discriminant bridge plus #132/#143 (alternating and irreducibility via local degrees) gives the large-degree endpoint at pinned branches. #250 reports an unconditional composition for 8<=n<=131071; #223's 26493 finite witnesses suffice for the nonsquare part. For 4–7, #147 contains the arithmetic Frobenius profiles, not a verified lift. Degree 4 is square and belongs only to the full target; n=5,6,7 still need the small-degree checked Galois proof; n=2,3 have separate results (#106 as reported in #303). n=1 is square. The fixed endpoint remains Yamamura.conjecture, not a restricted or weakened replacement.

## Verification / handoff

Python 3.13.5, SymPy 1.14.0: exact rational triangle grid u=i/1000, 0<=i<=666, and cutoff margin passed; 14 exact integer resultant controls computed, including n=21 residues above. Grid is a sanity check, not the proof of the inequality. Lean/Lake/Elan not installed; git ls-remote failed with "Could not resolve host: github.com". Fresh checkout, cache, repository unit tests, local Lean compilation, independent kernel replay and verifier NOT RUN. No graph promotions. First unresolved formal goal is compilation of weight_div_sqrt_le and mass_le_chebyshev. Then identify the mass definition with #303 and supply SmoothLowerBound by the normalized Weil formula. To reproduce:
```sh
lake exe cache get
lake env lean Yamamura/Research/SmoothChebyshevUpper.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
No unconditional completion claim; draft per AGENTS.md.

## Lean verification and proof graph integration

`Yamamura.Research.SmoothChebyshevUpper` compiled and kernel-replayed clean under Lean v4.36.0: `weight_div_sqrt_le` (the piecewise-linear majorant `w(n,k)/√k ≤ 2/(5√n)` via the exponential tangent), `weight_pos_half` (positive weight forces `x/2 < y`), and `mass_le_chebyshev` (the unconditional mass bound `≤ (16/5) log n` when all first-band primes split, using `psi_sub_theta_eq_sum_not_prime`). Registered as graph node `smooth-chebyshev-upper-input`. The actual #303 lower-bound connection, #223 character conversion, and the explicit-formula input remain unformalized.
