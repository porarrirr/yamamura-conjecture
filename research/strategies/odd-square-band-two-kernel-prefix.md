# Kernel-replayed odd-square witnesses and joined finite endpoint

Primary role: formalization, [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), node `target` (exploration). A finite formal certificate, distinct from larger external searches such as #220/#222. No new axiom or target, graph, workflow, or active-route change.

## What is proved

1. **Standalone:** every odd root `7 ≤ s ≤ 6001` (2,998 cases) has a Lean-checked second-band witness with exponent `e=1` at degree `n=s²`. For the chosen prime `p`, the checker proves `p≥5`, `2p<n<3p`, `n<p²`, and `3n(2^n+1)` is a nonsquare modulo `p`. Of these roots, 685 lie in the difficult third dyadic quarter. The maximum checked prime is 12,004,051.
2. **Joined odd-square endpoint:** combining the prefix with #124, #174 and #227 gives actual discriminant nonsquareness and the symmetric Galois group for every odd square with root **3 through 6001** (including degrees 9 and 25), and for every odd square outside the third dyadic quarter. The degree-25 witness is the third band at 7. At degree 9 the two long primes 5 and 7 establish irreducibility, Jordan gives alternating containment, and the dyadic criterion gives the odd permutation.
3. **Joined consecutive interval:** with #223's independent nonsquare certificate and the small-degree connections in the appendix, **every integer degree `8 ≤ n < 131072`** satisfies the actual Galois conjecture, without either analytic assumption. The names `yamamura_all_degrees_12_to_131071` and `yamamura_8_to_131071` are the two composition endpoints.
4. **Exact remaining large-degree sufficient obligations:** `yamamura_ge_eight_of_named_obligations` takes the two analytic estimates of #223 and the nonsquareness of the discriminant for each odd square with root `s>6001` in dyadic quarter 6. It then proves the symmetric Galois group for every degree `n≥8`. The estimates and the odd-square hypothesis are **not** discharged. Degrees 4–7 are not certified by this composition; degrees 1–3 are certified separately in #106/#88.

## Check design and replay

Each certificate row contains only the chosen prime. The verified reflection layer checks the band and the complete Euler exponent via modular binary powering. For primality, if `2≤p≤B²`, a composite p has a divisor between 2 and B. The checker proves `gcd(p,B!)=1`, with B chosen from 16, 64, 256, 1024, 4096. Each factorial literal is itself kernel-checked. This avoids relying on the Python sieve or on native Lean evaluation. The Euler-to-nonsquare lemma uses the elementary argument from #223 in an independent namespace.

```sh
lake exe cache get
python3 Yamamura/Research/check_odd_square_band_two_prefix.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

To regenerate the checked-in Lean data, add `--output /tmp/odd-square-prefix-generated` and compare the seven generated files. Exact Python 3.12 scan checks 6,517 prime candidates for these 2,998 roots and recomputes chosen-prime primality by direct trial division. A representative standalone kernel compile of the last shard took 6.58 s, peak child RSS 1,844,752 KiB (Lean/Mathlib 4.36.0). Standalone: 5,924 build jobs, eight tests and complete per-module replay.

## Temporary composition: pinned inputs

Put the following files in `Yamamura/Research/` of a **temporary** checkout; none are required for the standalone certificate. For the two #88 files only, mechanically change `namespace Yamamura.Research` and its matching `end Yamamura.Research` to `Yamamura.Research.PrimePort` to avoid duplicate definitions with #124. The table lists upstream blobs before that rename.

| PR | Head | File | Git blob |
| --- | --- | --- | --- |
| #106 | `e181c43eeee89d9cefc434091d44575d518e43f6` | `PAdicBandReduction.lean` | `6eccea0f241193eee91dc8e907ffbff6c6d29dfc` |
| #106 | `e181c43eeee89d9cefc434091d44575d518e43f6` | `ComplexConjugation.lean` | `e8575ff7a44194e1f0f81a79427ee6bd3d2e2f9e` |
| #124 | `a7ee29cfa3b6bdcb0758b0ff7700d795343253bc` | `DiscriminantObstructions.lean` | `004f8374aa3d16bd959c2d72e75a3dd4b662a004` |
| #124 | `a7ee29cfa3b6bdcb0758b0ff7700d795343253bc` | `SignAndPositivity.lean` | `65b1d645c3432376027b7f82fd97983b9751a503` |
| #117 | `e5a1731966538a1850e8a373952104946b1224af` | `DiscriminantGaloisBridge.lean` | `f14cd97c58f4fe51f23752f08271e06217312967` |
| #132 | `f052c6636c8086126981e89080c6bbb47b9a94ee` | `JordanPrimeInterval.lean` | `38d6e7ba21368be4ab7b44faae498e1a5484bfa5` |
| #132 | `f052c6636c8086126981e89080c6bbb47b9a94ee` | `JordanPrimeCycle.lean` | `ee0e59f5ba9b343f3682be45e200343cefa2e1e2` |
| #143 | `4e75dae8d30a3fc0026882dd989221b5ca18fc45` | `LongPrimeLocalDegree.lean` | `cf9143d2457e6fccc368c911c64f4226a6dcb566` |
| #174 | `18b4ded13d67269307c1ea122dbc15b24ec52979` | `ThirdBandLucas.lean` | `25550d7651de42436b9a287e94f9eeff8f5f1cac` |
| #227 | `9ec26e4bb815c99b0870e4b340867b61080aa523` | `DyadicDiscriminantMod8.lean` | `a6bedb58d6dcacf6735404ffb7c90734884f52b2` |
| #88 | `72b8d19cdad503dea7096fce319f16110a0d2899` | `Core.lean` | `598d42ee0b793e112378e008be2185d6b895c48a` |
| #88 | `72b8d19cdad503dea7096fce319f16110a0d2899` | `PrimeIrreducibility.lean` | `2477622ce8305f6ea8687888044c839461b4b449` |

For `ThirdBandIntegration.lean`, copy the exact code in [#174's composition note](https://github.com/porarrirr/yamamura-conjecture/blob/18b4ded13d67269307c1ea122dbc15b24ec52979/research/strategies/third-band-lucas-prime43.md) under the section headed “Checked temporary composition with #106 and #124” (git blob `da603726b438a988c32b0a226932dfcf7e304869`).
For the consecutive interval, also copy `EffectiveQuadraticConsumer.lean` and all `FiniteFirstBand*.lean` from #223 head `0b0da0b20e39172613108e07e35e0c6069467a98`. No port of GRH is used in the finite endpoint.

### `OddSquarePrefixEndpoint.lean`

```lean
import Yamamura.Research.OddSquareBandTwoAll
import Yamamura.Research.SignAndPositivity
import Yamamura.Research.DyadicDiscriminantMod8
import Yamamura.Research.ThirdBandIntegration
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


namespace Yamamura.Research.OddSquareBandTwoPrefix

theorem prefix_discriminant (s : ℕ) (hs : Odd s) (hlo : 7 ≤ s) (hhi : s ≤ 6001) :
    ¬ IsSquare (truncatedLog (s^2)).discr := by
  obtain ⟨p,hp,hp5,hp1,hp2,hp3,hp4⟩ := exists_band_two s hs hlo hhi
  have hn4 : s^2 % 4 = 1 := by
    obtain ⟨k,hk⟩ := hs
    rw [hk, show (2*k+1)^2 = 4*(k^2+k)+1 by ring]
    omega
  exact not_isSquare_discr_of_band2_nonsquare hp hp5 hn4 hp1 hp2 hp3 hp4

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem discr_25 : ¬ IsSquare (truncatedLog 25).discr := by
  apply ThirdBandLucas.discr_not_square_of_quad (p:=7) (e:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := ThirdBandLucas.norm_identity (K:=ZMod 7) (by decide) 24
  rw [ThirdBandLucas.lucas_eq_core] at h
  have hr : (ThirdBandLucas.geom (ZMod 7) 24).resultant (ThirdBandLucas.quad (ZMod 7)) 24 2 = 3 := by
    apply mul_left_cancel₀ (show (11 : ZMod 7) ≠ 0 by decide)
    exact h.trans (by decide)
  change ¬ IsSquare ((25 : ZMod 7) *
    (ThirdBandLucas.geom (ZMod 7) 24).resultant (ThirdBandLucas.quad (ZMod 7)) 24 2)
  rw [hr]
  decide

theorem discr_9 : ¬ IsSquare (truncatedLog 9).discr :=
  DyadicDiscriminantMod8.not_isSquare_discr_of_odd_square_three_quarters (s:=3)
    (by decide) (by decide) (by decide)

theorem square_dyadic_or_prefix_discriminant (s : ℕ) (hs : Odd s) (hlo : 3 ≤ s)
    (hw : s ≤ 6001 ∨ s^2 / 2^(Nat.log 2 (s^2)-2) ≠ 6) :
    ¬ IsSquare (truncatedLog (s^2)).discr := by
  rcases hw with h|h
  · by_cases h7 : 7 ≤ s
    · exact prefix_discriminant s hs h7 h
    · obtain ⟨u,hu⟩ := hs
      have hcases : s=3 ∨ s=5 := by omega
      rcases hcases with rfl|rfl
      · exact discr_9
      · exact discr_25
  · exact DyadicDiscriminantMod8.not_isSquare_discr_of_odd_square_three_quarters hlo
      (Nat.odd_iff.mp hs) h

private theorem gal9 : Nonempty ((truncatedLog 9).Gal ≃* Equiv.Perm (Fin 9)) := by
  classical
  have hir := LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes 9 5 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hd := LongPrimeLocalDegree.truncation_natDegree (n:=9) (by decide)
  have ha : DiscriminantGaloisBridge.alternatingRoots (truncatedLog 9) ≤
      (DiscriminantGaloisBridge.rootAction (truncatedLog 9)).range := by
    refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
      (truncatedLog 9) hir (hd.symm ▸ (by decide : 8 ≤ 9)) ?_
    intro p hp hb hf
    let _ : Fact p.Prime := ⟨hp⟩
    have hb' : 9 < 2*p := hd ▸ hb
    have hf' : p+3 ≤ 9 := hd ▸ hf
    obtain ⟨x,_,hdeg⟩ := LongPrimeLocalDegree.exists_long_band_local_degree p 9 (by omega) hb'
    exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree (truncatedLog 9) hir x hdeg
  exact DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare (by decide) discr_9 ha

theorem yamamura_odd_square_prefix_or_dyadic (s : ℕ) (hs : Odd s) (h3 : 3 ≤ s)
    (hw : s ≤ 6001 ∨ s^2 / 2^(Nat.log 2 (s^2)-2) ≠ 6) :
    Nonempty ((truncatedLog (s^2)).Gal ≃* Equiv.Perm (Fin (s^2))) := by
  by_cases h : s=3
  · subst s; exact gal9
  · have hn : 12 ≤ s^2 := by
      have h4 : 4 ≤ s := by omega
      nlinarith
    exact yamamura_large_of_nonsquare hn (square_dyadic_or_prefix_discriminant s hs h3 hw)

#print axioms yamamura_odd_square_prefix_or_dyadic

end Yamamura.Research.OddSquareBandTwoPrefix
```

### `OddSquareCombinedEndpoint.lean`

```lean
import Yamamura.Research.OddSquarePrefixEndpoint
import Yamamura.Research.FiniteFirstBandAll
import Yamamura.Research.EffectiveQuadraticConsumer

open Polynomial Yamamura Yamamura.Research

/-- What is left on the odd-square branch after the dyadic theorem and
certified prefix: only the third quarter and roots strictly past 6001. -/
def HardOddSquares : Prop :=
  ∀ s : ℕ, Odd s → 6001 < s →
    s^2 / 2^(Nat.log 2 (s^2)-2) = 6 →
    ¬ IsSquare (truncatedLog (s^2)).discr

private theorem even_square_discr {s : ℕ} (hs : Even s) (hn : 12 ≤ s^2) :
    ¬ IsSquare (truncatedLog (s^2)).discr := by
  apply not_isSquare_discr_of_mod_four_ne_one (by omega)
  obtain ⟨k,hk⟩ := hs
  rw [hk, show (k+k)^2 = 4*k^2 by ring]
  omega

private theorem odd_square_discr_when_covered (s : ℕ) (hs : Odd s)
    (h3 : 3 ≤ s) (hc : s ≤ 6001 ∨ s^2 / 2^(Nat.log 2 (s^2)-2) ≠ 6) :
    ¬ IsSquare (truncatedLog (s^2)).discr :=
  OddSquareBandTwoPrefix.square_dyadic_or_prefix_discriminant s hs h3 hc

private theorem nonsquare_discr_from_first_band {n : ℕ}
    (hn : 12 ≤ n) (hband : n % 4 = 1 → ¬n.Prime →
      ∃ p : ℕ, p.Prime ∧ n<2*p ∧ p<n ∧ ¬ IsSquare (n : ZMod p)) :
    ¬ IsSquare (truncatedLog n).discr := by
  by_cases h4 : n%4=1
  · by_cases hp : n.Prime
    · have h := not_isSquare_discr_of_odd_prime_pow (e:=1) hp (by omega) (by decide)
      simpa only [pow_one] using h
    · obtain ⟨p,hp,h1,h2,h3⟩ := hband h4 hp
      exact not_isSquare_discr_of_band1_nonsquare hp h4 h1 h2.le h3
  · exact not_isSquare_discr_of_mod_four_ne_one (by omega) h4

/-- Unconditional, consecutive interval; there is no square/nonsquare
restriction and no analytic hypothesis. -/
theorem yamamura_all_degrees_12_to_131071 {n : ℕ} (hn : 12 ≤ n) (hx : n < 131072) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  apply yamamura_large_of_nonsquare hn
  by_cases hs : IsSquare n
  · obtain ⟨s,hs⟩ := hs
    rw [← pow_two] at hs
    subst n
    rcases Nat.even_or_odd s with hs|hs
    · exact even_square_discr hs hn
    · have h3 : 3 ≤ s := by
        by_contra! h
        have hle : s ≤ 2 := by omega
        have ht := Nat.pow_le_pow_left hle 2
        omega
      have h6 : s ≤ 6001 := by
        by_contra! h
        have hmin : 6002 ≤ s := by omega
        have ht := Nat.pow_le_pow_left hmin 2
        norm_num at ht
        omega
      exact odd_square_discr_when_covered s hs h3 (Or.inl h6)
  · exact nonsquare_discr_from_first_band hn
      (fun h4 hnp => FiniteFirstBandWitness.exists_below_cutoff hx h4 hnp hs)

/-- The unrestricted large-degree endpoint follows from the two named
analytic estimates and the one explicit remaining odd-square hypothesis. -/
theorem yamamura_all_large_of_hard_odd_squares
    (hψ : EffectiveQuadraticConsumer.RationalEstimate)
    (hχ : EffectiveQuadraticConsumer.QuadraticEstimate)
    (hhard : HardOddSquares) {n : ℕ} (hn : 12 ≤ n) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  apply yamamura_large_of_nonsquare hn
  by_cases hs : IsSquare n
  · obtain ⟨s,hs⟩ := hs
    rw [← pow_two] at hs
    subst n
    rcases Nat.even_or_odd s with hs|hs
    · exact even_square_discr hs hn
    · have h3 : 3 ≤ s := by
        by_contra! h
        have hle : s ≤ 2 := by omega
        have ht := Nat.pow_le_pow_left hle 2
        omega
      by_cases h : s ≤ 6001 ∨ s^2 / 2^(Nat.log 2 (s^2)-2) ≠ 6
      · exact odd_square_discr_when_covered s hs h3 h
      · push Not at h
        exact hhard s hs (by omega) h.2
  · apply nonsquare_discr_from_first_band hn
    intro h4 hnp
    by_cases h : n < 131072
    · exact FiniteFirstBandWitness.exists_below_cutoff h h4 hnp hs
    · exact EffectiveQuadraticConsumer.exists_first_band_witness hψ hχ (by omega) h4 hnp hs

#print axioms yamamura_all_degrees_12_to_131071
#print axioms yamamura_all_large_of_hard_odd_squares
```

### `OddSquareSmallEndpoints.lean`

The extra toolchain-neutral proof at degree 10 combines the long prime 7 (any proper rational factor would have odd degree 3 or 7) with the absence of real roots of an even truncation. An odd-degree real polynomial has a root, so that factorization is impossible. At degree 11, use #88's prime-degree irreducibility. At degree 8 use the two long primes 5 and 7. The relevant Jordan prime windows at each of these degrees are then checked by #132.

```lean
import Yamamura.Research.OddSquareCombinedEndpoint
import Yamamura.Research.PrimeIrreducibility
import Yamamura.Research.ComplexConjugation
import Mathlib.FieldTheory.IsRealClosed.Real

open Polynomial Yamamura Yamamura.Research

namespace Yamamura.Research.LongPrimeLocalDegree

private theorem factorDegreeForSmall (n p : ℕ) [hp : Fact p.Prime]
    (hpn : p < n) (hnp : n < 2*p) {a b : ℚ[X]} (h : Yamamura.truncatedLog n = a*b)
    (ha : 0 < a.natDegree) (hb : 0 < b.natDegree) :
    a.natDegree = p ∨ a.natDegree = n-p := by
  obtain ⟨g, j, hgM, hjM, hgI, hjI, hgd, hjd, hF⟩ := long_band_two_factors p n hpn hnp
  let φ := algebraMap ℚ ℚ_[p]
  let A := a.map φ
  let B := b.map φ
  let F := (Yamamura.truncatedLog n).map φ
  have hF' : F = A*B := by simp [F, A, B, h]
  have hAd : A.natDegree = a.natDegree := natDegree_map_eq_of_injective φ.injective a
  have hBd : B.natDegree = b.natDegree := natDegree_map_eq_of_injective φ.injective b
  have hA0 : A ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hAd; omega
  have hB0 : B ≠ 0 := fun hz => by rw [hz, natDegree_zero] at hBd; omega
  have hFa : F.natDegree = n :=
    (natDegree_map_eq_of_injective φ.injective _).trans (truncation_natDegree (hp.out.pos.trans hpn))
  have hsum : a.natDegree + b.natDegree = n := by
    rwa [hF', natDegree_mul hA0 hB0, hAd, hBd] at hFa
  have hgj : g*j ∣ A*B := ⟨C F.leadingCoeff, by
    rw [← hF']
    exact hF.trans (mul_comm _ _)⟩
  have hgAB := (hgI.prime.dvd_mul.mp ((dvd_mul_right g j).trans hgj))
  have hjAB := (hjI.prime.dvd_mul.mp ((dvd_mul_left j g).trans hgj))
  have hg_j : IsCoprime g j := (hgI.isCoprime_or_dvd j).resolve_right fun hd => by
    have he := hgM.natDegree_le_of_dvd hjM.ne_zero hd
    rw [hgd, hjd] at he
    omega
  rcases hgAB with hg | hg <;> rcases hjAB with hj | hj
  · have hh := (hgM.mul hjM).natDegree_le_of_dvd hA0 (hg_j.mul_dvd hg hj)
    rw [hgM.natDegree_mul hjM, hgd, hjd, hAd] at hh
    omega
  · have h1 := hgM.natDegree_le_of_dvd hA0 hg
    have h2 := hjM.natDegree_le_of_dvd hB0 hj
    rw [hgd, hAd] at h1
    rw [hjd, hBd] at h2
    exact Or.inl (by omega)
  · have h1 := hjM.natDegree_le_of_dvd hA0 hj
    have h2 := hgM.natDegree_le_of_dvd hB0 hg
    rw [hjd, hAd] at h1
    rw [hgd, hBd] at h2
    exact Or.inr (by omega)
  · have hh := (hgM.mul hjM).natDegree_le_of_dvd hB0 (hg_j.mul_dvd hg hj)
    rw [hgM.natDegree_mul hjM, hgd, hjd, hBd] at hh
    omega

private theorem unitOfDegreeZeroForSmall {f : ℚ[X]} (hf : f ≠ 0) (hd : f.natDegree = 0) : IsUnit f := by
  rw [eq_C_of_natDegree_eq_zero hd, isUnit_C, isUnit_iff_ne_zero]
  intro hz
  exact hf (by rw [eq_C_of_natDegree_eq_zero hd, hz, C_0])


theorem irreducible10_from_real : Irreducible (truncatedLog 10) := by
  have hd := truncation_natDegree (n:=10) (by decide)
  have hn : 0 < (truncatedLog 10).natDegree := by rw [hd]; decide
  refine ⟨not_isUnit_of_natDegree_pos _ hn, ?_⟩
  intro a b hab
  have hF0 : truncatedLog 10 ≠ 0 := ne_zero_of_natDegree_gt hn
  have hab0 : a*b ≠ 0 := hab ▸ hF0
  have ha0 := left_ne_zero_of_mul hab0
  have hb0 := right_ne_zero_of_mul hab0
  by_contra! hnu
  have ha : 0 < a.natDegree := Nat.pos_of_ne_zero fun h =>
    hnu.1 (unitOfDegreeZeroForSmall ha0 h)
  have hb : 0 < b.natDegree := Nat.pos_of_ne_zero fun h =>
    hnu.2 (unitOfDegreeZeroForSmall hb0 h)
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hodd : Odd a.natDegree := by
    rcases factorDegreeForSmall 10 7 (by decide) (by decide) hab ha hb with h|h
    · rw [h]; decide
    · rw [h]; decide
  let φ := algebraMap ℚ ℝ
  let A := a.map φ
  have hAd : A.natDegree = a.natDegree := natDegree_map_eq_of_injective φ.injective a
  obtain ⟨x,hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f:=A) (hAd ▸ hodd)
  have hx0 : A.eval x = 0 := hx
  have hroot : aeval x (truncatedLog 10) = 0 := by
    rw [hab,map_mul]
    have hz : aeval x a = 0 := by
      rw [← eval_map_algebraMap]
      exact hx0
    rw [hz,zero_mul]
  have hpos := ComplexConjugation.truncatedLog_eval_pos_of_even (m:=5) (by decide) x
  change 0 < aeval x (truncatedLog 10) at hpos
  linarith

end Yamamura.Research.LongPrimeLocalDegree

private theorem symmetric_small_ge_eight {n : ℕ} (hn : 8 ≤ n)
    (hir : Irreducible (truncatedLog n)) (hD : ¬ IsSquare (truncatedLog n).discr) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  classical
  have hn0 : 0 < n := by omega
  have hd := LongPrimeLocalDegree.truncation_natDegree hn0
  apply DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare (by omega) hD
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) hir (hd.symm ▸ hn) ?_
  intro p hp hb hf
  let _ : Fact p.Prime := ⟨hp⟩
  have hb' : n < 2 * p := hd ▸ hb
  have hf' : p + 3 ≤ n := hd ▸ hf
  obtain ⟨x, _, hdegree⟩ := LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb'
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree (truncatedLog n) hir x hdegree

theorem yamamura_8_to_131071 {n : ℕ} (hlo : 8 ≤ n) (hhi : n < 131072) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  by_cases hn : 12 ≤ n
  · exact yamamura_all_degrees_12_to_131071 hn hhi
  have hn' : n ≤ 11 := by omega
  interval_cases n
  · apply symmetric_small_ge_eight (by decide) _ (not_isSquare_discr_of_mod_four_ne_one (by decide) (by decide))
    exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes 8 5 7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OddSquareBandTwoPrefix.yamamura_odd_square_prefix_or_dyadic 3 (by decide) (by decide) (Or.inl (by decide))
  · exact symmetric_small_ge_eight (by decide) LongPrimeLocalDegree.irreducible10_from_real
      (not_isSquare_discr_of_mod_four_ne_one (by decide) (by decide))
  · exact symmetric_small_ge_eight (by decide) (PrimePort.truncatedLog_irreducible_of_prime (by decide))
      (not_isSquare_discr_of_mod_four_ne_one (by decide) (by decide))

#print axioms yamamura_8_to_131071

theorem yamamura_ge_eight_of_named_obligations
    (hψ : EffectiveQuadraticConsumer.RationalEstimate)
    (hχ : EffectiveQuadraticConsumer.QuadraticEstimate)
    (hhard : HardOddSquares) {n : ℕ} (hn : 8 ≤ n) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  by_cases h : 12 ≤ n
  · exact yamamura_all_large_of_hard_odd_squares hψ hχ hhard h
  · exact yamamura_8_to_131071 hn (by omega)

#print axioms yamamura_ge_eight_of_named_obligations
```
