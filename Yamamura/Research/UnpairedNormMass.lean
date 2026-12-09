module

import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary ingredients for the rotated-conjugate norm bound.
The cyclotomic ideal and archimedean bridges are proved separately in the strategy note. -/

@[expose] public section

namespace Yamamura.UnpairedNormMass

/-- Cancel a rational-prime product in a common conjugate ideal using a Bézout witness. -/
theorem cancel_multiplier {R : Type*} [CommRing R] (I : Ideal R)
    {a a' b u v w delta : R} (ha : a ∈ I) (ha' : a' ∈ I)
    (hbez : v * a + w * b = 1) (hd : b * delta = a - u * a') :
    delta ∈ I := by
  have hb : b * delta ∈ I := hd ▸ I.sub_mem ha (I.mul_mem_left u ha')
  have h : delta = (delta * v) * a + w * (b * delta) := by
    calc
      delta = delta * 1 := (mul_one _).symm
      _ = delta * (v * a + w * b) := by rw [hbez]
      _ = _ := by ring
  rw [h]
  exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)

/-- Multiplying pointwise rotated-difference bounds incurs no height factor. -/
theorem product_bound {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (s : Finset ι) (B : K) (hB : 0 < B)
    (a delta : ι → K) (hd : ∀ i ∈ s, 0 ≤ delta i)
    (h : ∀ i ∈ s, B * delta i ≤ 2 * a i) :
    B ^ s.card * (∏ i ∈ s, delta i) ≤ 2 ^ s.card * (∏ i ∈ s, a i) := by
  classical
  simpa only [Finset.prod_mul_distrib, Finset.prod_const] using
    (Finset.prod_le_prod₀ (fun i hi => mul_nonneg (le_of_lt hB) (hd i hi)) h)

/-- Two coefficient vectors coincide in a small target. -/
theorem coefficient_grid_collision (m T : ℕ) {G : Type*} [Fintype G]
    (f : (Fin m → Fin (T + 1)) → G) (h : Fintype.card G < (T + 1) ^ m) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  classical
  have hcard : (Finset.univ : Finset G).card <
      (Finset.univ : Finset (Fin m → Fin (T + 1))).card := by
    simpa only [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin] using h
  obtain ⟨x, _, y, _, hxy, hmap⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hcard
      (by simp [Set.MapsTo])
  exact ⟨x, y, hxy, hmap⟩

/-- One dyadic shift on the half-open unit interval, written without floors. -/
def shift {K : Type*} [Field K] [LinearOrder K] [DecidableLT K] (x : K) : K := if x < 1 / 2 then 2 * x else 2 * x - 1

private theorem shift_range {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x : K} (hx : 0 ≤ x ∧ x < 1) :
    0 ≤ shift x ∧ shift x < 1 := by
  unfold shift
  split_ifs with h
  · constructor <;> linarith [hx.1, hx.2]
  · have := le_of_not_gt h
    constructor <;> linarith [hx.1, hx.2]

/-- An orbit's choices of lower or upper half determine the initial point. -/
theorem binary_rigidity {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] {x y : K} (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (h : ∀ n : ℕ, ((shift^[n]) x < 1 / 2) ↔ ((shift^[n]) y < 1 / 2)) :
    x = y := by
  have hmem (z : K) (hz : 0 ≤ z ∧ z < 1) (n : ℕ) :
      0 ≤ (shift^[n]) z ∧ (shift^[n]) z < 1 := by
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [Function.iterate_succ_apply']; exact shift_range ih
  have hdist (n : ℕ) : (shift^[n]) x - (shift^[n]) y = 2 ^ n * (x - y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', shift, shift, pow_succ]
      by_cases hnx : (shift^[n]) x < 1 / 2
      · rw [ite_eq_left hnx, ite_eq_left ((h n).mp hnx)]
        linarith
      · rw [ite_eq_right hnx, ite_eq_right (fun hny => hnx ((h n).mpr hny))]
        linarith
  have hpow (n : ℕ) : (n : K) + 1 ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have hn : (0 : K) ≤ n := by positivity
      linarith
  by_contra hn
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / |x - y|)
  have hbig : 1 < (n : K) * |x - y| := (div_lt_iff₀ hpos).mp hn'
  have hlarge : 1 < (2 : K) ^ n * |x - y| := by
    apply lt_of_lt_of_le hbig
    exact mul_le_mul_of_nonneg_right (by linarith [hpow n]) hpos.le
  have hsmall : |(shift^[n]) x - (shift^[n]) y| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [(hmem x hx n).1, (hmem x hx n).2,
      (hmem y hy n).1, (hmem y hy n).2]
  rw [hdist, abs_mul, abs_of_nonneg (by positivity : (0 : K) ≤ 2 ^ n)] at hsmall
  exact (not_lt_of_ge hlarge.le) hsmall

/-- The even mass in an orbit-weight sum consists of repeated depth at a
single coordinate and pairings of the coordinates at odd depth. -/
theorem half_sum_decomposition {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    (∑ i ∈ s, a i) / 2 =
      (∑ i ∈ s, a i / 2) + (∑ i ∈ s, a i % 2) / 2 := by
  have hpoint (i : ι) : a i = 2 * (a i / 2) + a i % 2 := by
    omega
  have htotal : (∑ i ∈ s, a i) =
      2 * (∑ i ∈ s, a i / 2) + (∑ i ∈ s, a i % 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hpoint i
  omega

/-- After removal of any complementary mass, an even surplus fits within
the repeated-depth plus distinct-coordinate pairing budget. -/
theorem even_surplus_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) (b : ℕ)
    (hs : ((∑ i ∈ s, a i) - b) % 2 = 0) :
    (∑ i ∈ s, a i) - b ≤
      2 * ((∑ i ∈ s, a i / 2) + (∑ i ∈ s, a i % 2) / 2) := by
  rw [← half_sum_decomposition]
  omega

end Yamamura.UnpairedNormMass
