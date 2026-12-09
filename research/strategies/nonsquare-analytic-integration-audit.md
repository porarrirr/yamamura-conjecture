# Nonsquare-degree analytic integration audit

Refs #1 (target, exploration), #117, #124, #132, #143, #147, #151, #178, #192, #223, #250, #252, #258. Primary role: formalization support. This note records a mathematical bridge and an independent finite-profile cross-check, not a completed formal proof. No change to Target, graph, route, lockfile or verifier.

## Pinned status

Base main 00c744462ecc6345bdaab4d24841d3acf07b9029; main STATUS still says exploration, route unselected. The referenced PRs are not merged. #223 head 0b0da0b20e39172613108e07e35e0c6069467a98, #250 head 9433882561a1ce327cf8e9e9d10279b20044d177, #252 head e145c6246ab319991d4f7fce60972866360bd61a, #258 head c3d8050a4eaf9311f9384fcbfa3c4fe5cc290571. All must be composed explicitly, not assumed to be in main.

## Exact outstanding hypotheses

From #223 EffectiveQuadraticConsumer.lean lines 25–39:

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

Neither is proved by #223. #252 is an independent conditional consumer at 53667, not a discharge of these estimates. Use #223's already checked 131072 cutoff and finite certificate (26493 composite nonsquares) rather than introducing another threshold. #250 reports an unconditional pinned composition for 8 ≤ n < 131072.

## #258 statement audit (source, not independent kernel replay)

Read vendor/grh/src/Statements.lean, Main.lean, New/Main.lean, New/Reduction/OneSidedBound.lean (terminal theorem and preceding bounds), scripts/PrintAxioms.lean, README and lakefile.toml at the pinned head. The statement definitions import Mathlib alone. For example:

```lean
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```

The quantification is over every positive modulus and every complex Dirichlet character, not just real, primitive, or bounded conductor. The pole exception applies only to the principal character at s=1. The strip theorem has exactly the ordinary open-strip condition; the half-plane theorem also covers the line Re=1 except the pole. The primitive variant simply specializes it. The RH endpoint has type Mathlib RiemannHypothesis, and RiemannZetaZerosOnLine excludes the negative even integers and the pole, not arbitrary zeros.

Main.lean calls New.grh (half-plane theorem), New.zeros_on_line and New.zeta_zeros_on_line. The latter use reflection by the functional equation and nonvanishing of the relevant gamma factor. The terminal New.grh proof induces characters to modulus 18480*q and applies a one-sided criterion to primeRemainder; it is not a theorem conditional on GRH. The preceding eventual bound is for fixed parameters and cannot be substituted for uniform explicit prime-sum error estimates.

Both root and vendor Mathlib pins are fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Lean 4.36.0. #258 reports kernel replay and the three standard axioms for its five theorems, but also reports a cached rather than clean build. The PR workflow lookup returned no pull_request runs for this head. I did not inspect all ~300k lines or independently run any kernel. No claim of a fresh verification.

External corroboration: https://math.mit.edu/~drew/shortgrh/ (updated 2026-11-27) records independent sandboxed comparator --paranoid checks on upstream 72fead10 (Lean 4.35.0), including statement comparison, axiom checks and multiple kernels. This is strong evidence for upstream, not an independent check of the 4.36 migration. In a fresh 4.36 checkout, run the vendor commands below, print full elaborated statements with pp.all, compare to a Mathlib-only challenge, and audit the combined endpoint's axioms. Verify the imported definition of riemannZeta and LFunction, not just names.

## Rational branch: exact integration plan

Sutherland's https://github.com/AndrewVSutherland/schoenfeld-rh-lean at 0e52d7b1 has theorem schoenfeld_strict_bound_iff_riemannHypothesis and the independently checked composition with the compact GRH proof gives schoenfeld_strict_bound:
```lean
∀ x : ℝ, 73.2 ≤ x →
  |Chebyshev.psi x - x| < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi)
```
Port the equivalence (including its imported xi/Hadamard/digamma prerequisites) to the pinned 4.36 Mathlib, then apply its backward/forward direction from the verified Mathlib RH (for bound iff RH, use .mpr). Finally apply #223 rationalEstimate_of_schoenfeld. The constant weakening is justified by 8π > 24. This is an exact dependency chain, not a completed port.

## Real quadratic bridge: mathematical proof

Let d>1 be squarefree with d=1 mod 4 and K=Q(sqrt(d)). Its ring of integers is Z[(1+sqrt(d))/2] and absolute discriminant is d. Write chi(m)=(m/d) using Jacobi with odd denominator d; this is the primitive even character modulo d. In particular chi(2)=(-1)^((d²-1)/8), not a Jacobi symbol with even denominator.

For every rational prime p and j≥1, the coefficient at p^j in -ζ'_K/ζ_K is (1+chi(p)^j) log p. Proof:
* split: two norm-p prime ideals, contributing 2 log p for every j;
* inert: one norm-p² prime ideal, contributing 2 log p for even j and 0 for odd j;
* ramified: one norm-p prime ideal, contributing log p for every j.
These cases hold at p=2 as well: the minimal polynomial t²-t+(1-d)/4 splits mod 2 exactly when d=1 mod 8 and is irreducible for d=5 mod 8; 2 is unramified. Multiplicativity of chi gives chi(p^j)=chi(p)^j. Summing finitely over prime powers proves ψ_K(x)=quadPsi d x, including integer endpoints. No missing ramified Euler factor.

The same local factors give ζ_K(s)=ζ(s)L(s,chi) in Re(s)>1, then by meromorphic continuation away from the pole. The product is nonzero in Re(s)>1/2 away from s=1 by the two #258 statements. Thus its Dedekind GRH premise in Grenié–Molteni follows; this is a mathematical proof, not an existing Lean declaration.

Use Grenié–Molteni, Math. Comp. 85 (2016), 889–906, Corollary 1.2 eq. (1.5), https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf (page 3 of PDF). Verified the formula and x≥100 against the original. Its bound is sqrt(x) times ((log(x)/(2π)+2) log(Delta_K) + ((log(x)^2/(8π))+2)[K:Q]). Substitute Delta_K=d, degree=2, and ψ_K=quadPsi, and #223 quadraticEstimate_of_grenieMolteni applies (2π>6, 8π>24).

Formal tasks: (a) connect #223 QuadraticPrimeSumCharacter's primitive character to the field discriminant and prime splitting, (b) define/identify Dedekind zeta and its coefficients, prove meromorphic factorization, (c) transfer nonvanishing, (d) formalize the effective estimate, not just an asymptotic prime ideal theorem. The analytic proof requires completed zeta/Hadamard/logarithmic derivative, zero counts and zero sum bounds, truncated or smoothed explicit formula, and certified numerical inequalities at the required constants. A possible smaller implementation is to work directly with the product ζ(s)L(s,chi), using its two gamma factors and conductor d; this avoids formalizing the ring-of-integers splitting theorem for the *analytic* proof, since #223 already identifies the prime-sum logarithmic derivatives. But the explicit formula and all uniform constants still need proof. A result with an unspecified O constant or conductor-dependent eventual cutoff is insufficient.

## Finite-degree audit and independent cross-check

#147 already provides mathematical certificates for 4–11 and is a draft; #250 reports a verified pinned composition for 8–11. The following independent SymPy 1.14.0 run reproduces the cycle argument for 4–7 and extends the explicit profile table down to 2 and 3. It does not supersede #147 or prove the Frobenius lift in Lean.

For n=2 use p=3 irreducible. For n=3 use p=11 irreducible and p=5 profile (1,2). For n≥4 use the three profiles (n), (1,n-1), and one 2-cycle with other lengths odd:

|n|n-cycle prime| (1,n-1) prime | isolated transposition prime and profile |
|---|---|---|---|
|4|47|13|7: (1,1,2)|
|5|67|13|7: (2,3)|
|6|7|17|11: (1,2,3)|
|7|23|11|31: (2,5)|

All primes exceed n and all reductions are squarefree of degree n. With L=lcm(1,...,n), use the integer polynomial L F_n. Good reduction yields the specified Frobenius permutations. The n-cycle makes the group transitive, the (n-1)-cycle makes the stabilizer of its fixed point transitive on the other points, hence the group is doubly transitive. Raise the third permutation to the lcm of the odd cycle lengths to get a transposition. Conjugation then produces every transposition. The n=3 case follows directly by a 3-cycle and a transposition. Degree 1 is linear, with trivial splitting field, already treated by #117; degree 2 has Galois group C2 by the irreducible quadratic certificate. Degree 4 is square but required for the full target.

Reproduction (executed in Python, 15 profiles, all passed):
```python
import sympy as s
from math import lcm
x=s.symbols('x')
pairs={2:[3],3:[11,5],4:[47,13,7],5:[67,13,7],6:[7,17,11],7:[23,11,31]}
profiles={2:[(2,)],3:[(3,),(1,2)],4:[(4,),(1,3),(1,1,2)],
          5:[(5,),(1,4),(2,3)],6:[(6,),(1,5),(1,2,3)],
          7:[(7,),(1,6),(2,5)]}
for n,ps in pairs.items():
    L=lcm(*range(1,n+1))
    f=s.Poly(L+sum(L//i*x**i for i in range(1,n+1)),x)
    for p,expected in zip(ps,profiles[n]):
        assert p>n and s.isprime(p)
        g=s.Poly(f,x,modulus=p).monic()
        a,fs=s.factor_list(g)
        assert a==1 and all(e==1 and t.is_irreducible for t,e in fs)
        assert s.prod(t for t,e in fs)==g
        assert tuple(sorted(t.degree() for t,e in fs))==expected
```

Formal gap: a good-reduction Frobenius cycle theorem for the actual root action, finite field irreducibility and group closure. #283 and #282 may provide local residue bridges; check exact statements before using them. Do not mark 4–7 formal on this basis.

## Endpoint and verification

After the two estimates, use #223's pinned composition with #124 for nonsquare discriminants at n≥2, and #117/#132/#143 for Galois groups at n≥12. #250's unconditional interval already includes 8–11. Thus the nonsquare endpoint has no dependency on the hard odd-square hypothesis, but a fully formal endpoint needs the small cases 2,3,5,6,7. (1,4 are square; still needed for the full conjecture.) In group terms A_n and any odd element generate S_n; a nonsquare discriminant gives the odd element via the scaled Vandermonde.

Lean 4.36.0 now contains `Yamamura.Research.NonsquareAnalyticAudit`: kernel-reduced exact scale factors, finite-profile prime bounds, degree sums, transposition extraction periods, and the finite profile count. The good-reduction Frobenius cycle theorem, irreducible-factor bridge, group closure, Schoenfeld/Grenié-Molteni estimates, and endpoint composition remain unformalized; no independent kernel audit or formal graph edge is asserted. Local verification: PASS SymPy replay of 15 finite Frobenius profiles; PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No change to fixed Target.lean. `Yamamura.Research.QuadraticEulerFactorInput` kernel-checks the Euler-factor coefficient cases of the real-quadratic bridge: character multiplicativity `χ(p^j)=χ(p)^j`, the split factor `2`, the inert parity dichotomy `2`/`0`, and the ramified factor `1` for `j≥1`. Next first unresolved analytic goal: port schoenfeld_strict_bound_iff_riemannHypothesis to 4.36, then produce RationalEstimate and QuadraticEstimate as actual theorems. Next commands on a fresh checkout with pinned sources:
```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
cd vendor/grh
lake exe cache get
lake build
lake env leanchecker --fresh Main
lake env lean scripts/PrintAxioms.lean
```
Vendor commands require composing #258 (including its stacked base) first; any dependency or verifier modification must be handled separately per AGENTS. Run the root verifier again after integrating the estimates and endpoints. The final all-degree Result.lean and --require-result are not justified by this note.
