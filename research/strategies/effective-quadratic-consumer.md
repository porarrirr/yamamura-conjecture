# Effective nonsquare-degree consumer and finite first-band witnesses

Primary role: formalization for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), node `target` (exploration). This addresses the nonsquare-degree branch from #178. It is independent of the local-coefficient work on genuine square degrees. No changes to the fixed target, proof graph, or active route.

## Exact scope

- For **every composite nonsquare** integer `n=1 mod 4` with `n≥2^17`, the standalone theorem `exists_first_band_witness` produces a prime strictly between `n/2` and `n` at which `n` is a quadratic nonresidue, **given** the two named propositions `RationalEstimate` and `QuadraticEstimate`. No analytic estimate is introduced as an axiom or claimed proved locally.
- The finite interval `n<2^17` has an **unconditional kernel-checked** first-band witness in every such composite nonsquare degree, via `FiniteFirstBandWitness.exists_below_cutoff`. There are 26,493 composite nonsquare degrees in this interval (independent generator count). All 32,768 entries `n=4i+1` are checked, including the claimed prime and square skips. The largest chosen prime is 65,563; the maximum offset from `floor(n/2)` is 161 at `n=120665`, `p=60493`.
- A temporary composition with #124 proves `discr_nonsquare_degree_of_estimates` for **all nonsquare degrees n≥2**: the first-band argument handles the composite case, the odd-prime-power result handles primes, and the other congruence classes use the existing unconditional result. Composing with #117/#132/#143 further proves the symmetric Galois group for **every nonsquare degree n≥12**, under those two estimates. The smaller-degree Galois endpoints are not claimed in that composition.
- None of these statements settles the **square-degree** obstruction in the conjecture. In particular, for square `n` the first-band unit character `n mod p` cannot be a nonresidue.

## Analysis and precise remaining inputs

The consumer uses weakened versions of [Schoenfeld's explicit rational prime bound](https://math.mit.edu/~drew/shortgrh/#schoenfeld) and [Grenié–Molteni, Corollary 1.2, (1.5)](https://arxiv.org/pdf/1312.4463v4) for real quadratic fields. The hypotheses are stated directly on the prime-power sums they must control. Lean checks that the two published formula shapes, once available as statements about these sums, imply the weaker constants used here.

Let `d` be the squarefree kernel of `n`, so `n=s²d). For odd primes, quadratic reciprocity identifies the characters `Jacobi(p,d)` and `Jacobi(d,p)` because `d=1 mod 4`. At two, **use `Jacobi(2,d)`**, not the extension of Mathlib's `Jacobi(d,k)` to even denominators. `QuadraticPrimeSumCharacter.lean` builds precisely this Dirichlet character, proves primitivity when the modulus is odd and squarefree, and identifies the complex Dirichlet series of the prime-sum coefficients on the half-plane of absolute convergence with the two logarithmic-derivative terms (zeta and the character L-series). It does **not** identify the number field's Dedekind zeta function with their product or prove the effective bound.

If all the primes between `n/2` and `n` split, these primes alone force the quadratic Chebyshev increment to be at least twice the ordinary prime-only increment. Other prime-power contributions are nonnegative. There is no ramified prime in that open interval: such a prime would divide the composite degree and be strictly between half the degree and the degree. Combining both error estimates, `psi_sub_theta_le`, and `sqrt(n/2) ≤ (5/7)sqrt(n)` would force
```text
sqrt(n)/2 ≤ (12/7)((log n)^2/3 + 2 log n + 4) + 4 log n.
```
The module checks the strict reverse for all `n≥131072` by exact arithmetic at the cutoff and the exponential tangent inequality. This avoids the smaller decimal margin at 53,667 in #178.

Sutherland's external comparator audit reports the exact Schoenfeld theorem on **Lean 4.35.0** (compact GRH commit `72fead10`; Schoenfeld code commit `0e52d7b1`). This PR does not import or port that result to the 4.36.0 repository. The effective quadratic estimate, and its transfer from the appropriate quadratic number field or a direct Dirichlet-side proof, remain unproved in this project. The new Dirichlet character and coefficient identity are a bridge toward that obligation, not its discharge.

## Finite replay

The checked-in eight small data shards have a deterministic generator. For a composite nonsquare `n`, the datum is `p-floor(n/2)`; zero claims primality of `n`, and an entry at least 1000 claims a square root after subtracting 1000. The Lean checker proves its binary Euler computation and its bounded primality criterion. To make kernel computation tractable, for `363≤n≤131072` it uses one gcd against the product of the primes at most 362, whose completeness and primality are also checked. All chunk proofs use ordinary kernel reduction, not native evaluation, external assumptions, or a trusted sieve.

```sh
lake exe cache get
python3 Yamamura/Research/check_effective_quadratic_cutoff.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

To regenerate the shards without touching the checkout, pass `--output /tmp/yamamura-generated` to the Python script and compare the nine generated files to the checked-in files. The first prototype used Lean's default `decide Nat.Prime` on large literals and exhausted recursion/memory; the gcd checker replaces that route.

## Temporary-composition replay

Add exactly these two #124 source files under `Yamamura/Research/` in a temporary checkout:

| PR head | File | Git blob |
| --- | --- | --- |
| #124 `a7ee29cfa3b6bdcb0758b0ff7700d795343253bc` | `DiscriminantObstructions.lean` | `004f8374aa3d16bd959c2d72e75a3dd4b662a004` |
| #124 `a7ee29cfa3b6bdcb0758b0ff7700d795343253bc` | `SignAndPositivity.lean` | `65b1d645c3432376027b7f82fd97983b9751a503` |

Save this consumer in `Yamamura/Research/EffectiveQuadraticIntegration.lean`:

```lean
module

public import Yamamura.Research.EffectiveQuadraticConsumer
public import Yamamura.Research.FiniteFirstBandAll
public import Yamamura.Research.SignAndPositivity

@[expose] public section

namespace Yamamura.Research.EffectiveQuadraticConsumer

open Polynomial

/-- All nonsquare degrees, with exactly the named analytic inputs.
This does not cover the genuinely square degrees. -/
theorem discr_nonsquare_degree_of_estimates (hψ : RationalEstimate) (hχ : QuadraticEstimate)
    {n : ℕ} (hn : 2 ≤ n) (hns : ¬ IsSquare n) : ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  by_cases h4 : n % 4 = 1
  · by_cases hnp : n.Prime
    · have h := not_isSquare_discr_of_odd_prime_pow (e:=1) hnp (by omega) (by decide)
      simpa only [pow_one] using h
    · have hw : ∃ p : ℕ, p.Prime ∧ n<2*p ∧ p<n ∧ ¬ IsSquare (n:ZMod p) := by
        by_cases hlt : n < 131072
        · exact FiniteFirstBandWitness.exists_below_cutoff hlt h4 hnp hns
        · exact exists_first_band_witness hψ hχ (by omega) h4 hnp hns
      obtain ⟨p,hp,hlo,hhi,hw⟩ := hw
      exact not_isSquare_discr_of_band1_nonsquare hp h4 hlo hhi.le hw
  · exact not_isSquare_discr_of_mod_four_ne_one hn h4

#print axioms discr_nonsquare_degree_of_estimates

end Yamamura.Research.EffectiveQuadraticConsumer
```

For the conditional Galois endpoint at all nonsquare `n≥12`, also add these files in the same temporary checkout:

| PR head | File | Git blob |
| --- | --- | --- |
| #117 `e5a1731966538a1850e8a373952104946b1224af` | `DiscriminantGaloisBridge.lean` | `f14cd97c58f4fe51f23752f08271e06217312967` |
| #132 `f052c6636c8086126981e89080c6bbb47b9a94ee` | `JordanPrimeInterval.lean` | `38d6e7ba21368be4ab7b44faae498e1a5484bfa5` |
| #132 `f052c6636c8086126981e89080c6bbb47b9a94ee` | `JordanPrimeCycle.lean` | `ee0e59f5ba9b343f3682be45e200343cefa2e1e2` |
| #143 `4e75dae8d30a3fc0026882dd989221b5ca18fc45` | `LongPrimeLocalDegree.lean` | `cf9143d2457e6fccc368c911c64f4226a6dcb566` |

Save the following as `Yamamura/Research/EffectiveQuadraticLargeEndpoint.lean`, then rerun the verifier. The two analytic inputs remain explicit theorem arguments, not additional axioms.

```lean
import Yamamura.Research.EffectiveQuadraticIntegration
import Yamamura.Research.LongPrimeLocalDegree
import Yamamura.Research.JordanPrimeCycle
import Yamamura.Research.DiscriminantGaloisBridge

open Polynomial Yamamura Yamamura.Research

theorem truncation_irreducible_large {n : ℕ} (hn : 12 ≤ n) : Irreducible (truncatedLog n) := by
  obtain ⟨p, q, hp, hq, hpq, hp1, hp2, hq1, hq2⟩ := JordanPrimeInterval.exists_two_primes_mid n hn
  exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes n p q hp hq hpq hp1 hp2 hq1 hq2

theorem truncation_alternating_large {n : ℕ} (hn : 12 ≤ n) :
    DiscriminantGaloisBridge.alternatingRoots (truncatedLog n) ≤
      (DiscriminantGaloisBridge.rootAction (truncatedLog n)).range := by
  classical
  have hn0 : 0 < n := by omega
  have hd := LongPrimeLocalDegree.truncation_natDegree hn0
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) (truncation_irreducible_large hn) (hd.symm ▸ (by omega : 8 ≤ n)) ?_
  intro p hp hb hf
  let : Fact p.Prime := ⟨hp⟩
  have hb' : n < 2 * p := hd ▸ hb
  have hf' : p + 3 ≤ n := hd ▸ hf
  obtain ⟨x, _, hdegree⟩ := LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb'
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree (truncatedLog n)
    (truncation_irreducible_large hn) x hdegree

theorem yamamura_large_of_nonsquare {n : ℕ} (hn : 12 ≤ n)
    (hD : ¬ IsSquare (truncatedLog n).discr) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) :=
  DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) hD (truncation_alternating_large hn)

#print axioms yamamura_large_of_nonsquare
#print axioms truncation_alternating_large

theorem yamamura_nonsquare_degree_of_estimates
    (hψ : EffectiveQuadraticConsumer.RationalEstimate)
    (hχ : EffectiveQuadraticConsumer.QuadraticEstimate)
    {n : ℕ} (hn : 12 ≤ n) (hns : ¬ IsSquare n) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) :=
  yamamura_large_of_nonsquare hn
    (EffectiveQuadraticConsumer.discr_nonsquare_degree_of_estimates hψ hχ (by omega) hns)

#print axioms yamamura_nonsquare_degree_of_estimates
```
