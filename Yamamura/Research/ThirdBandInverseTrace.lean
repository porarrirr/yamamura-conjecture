import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Arithmetic kernels for the inverse and shifted-period selectors for the
actual quadratic (X^2+(3/2)X+3). The local-to-global discriminant and
number field S-unit arguments are in the companion note. -/

open Finset

namespace Yamamura.Research.ThirdBandInverseTrace

def integralTrace {R : Type*} [Ring R] : ℕ → R
  | 0 => 2
  | 1 => -3
  | m + 2 => -3 * integralTrace (m + 1) - 12 * integralTrace m

theorem integralTrace_pair {R : Type*} [CommRing R] {a b : R}
    (hs : a + b = -3) (hp : a * b = 12) (m : ℕ) :
    integralTrace m = a ^ m + b ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [integralTrace]; ring
  | one => simpa [integralTrace] using hs.symm
  | more m ih₀ ih₁ =>
    simp only [integralTrace, ih₀, ih₁]
    rw [← hs, ← hp]
    simp only [pow_succ]
    ring

theorem double_period_iff_trace {K : Type*} [Field K] {a b : K} {m : ℕ}
    (hq : (a * b) ^ m = -1) :
    (a ^ (2 * m) = 1 ∧ b ^ (2 * m) = 1) ↔ a ^ m + b ^ m = 0 := by
  rw [mul_pow] at hq
  rw [mul_comm 2 m, pow_mul, pow_mul]
  constructor
  · rintro ⟨ha, hb⟩
    rcases sq_eq_one_iff.mp ha with h | h
    · rw [h, one_mul] at hq
      rw [h, hq, add_neg_cancel]
    · rw [h, neg_mul, one_mul] at hq
      have hh : b ^ m = 1 := by linear_combination -hq
      rw [h, hh, neg_add_cancel]
  · intro ht
    have he : b ^ m = -a ^ m := by linear_combination ht
    rw [he] at hq ⊢
    have h : (a ^ m) ^ 2 = 1 := by linear_combination -hq
    exact ⟨h, by rw [neg_sq, h]⟩

theorem opposite_powers_no_interchange {K : Type*} [Field K] {a b : K} {m : ℕ}
    (hchar : (2 : K) ≠ 0) (hq : (a * b) ^ m = -1)
    (ht : a ^ m + b ^ m = 0) (σ : K →+* K) : σ a ≠ b := by
  intro hs
  have hp := (double_period_iff_trace hq).mpr ht
  have ha : (a ^ m) ^ 2 = 1 := by simpa only [← pow_mul, mul_comm m 2] using hp.1
  have he : σ (a ^ m) = b ^ m := by rw [map_pow, hs]
  rcases sq_eq_one_iff.mp ha with h | h
  · rw [h, map_one] at he
    rw [h, ← he] at ht
    exact hchar (by linear_combination ht)
  · rw [h, map_neg, map_one] at he
    rw [h, ← he] at ht
    exact hchar (by linear_combination -ht)

theorem ratio_period_iff_trace {R : Type*} [CommRing R] {a b v : R} {m : ℕ}
    (hb : IsUnit b) (hv : v * b = -a) (hm : Odd m) :
    v ^ m = 1 ↔ a ^ m + b ^ m = 0 := by
  have h := congrArg (fun x : R => x ^ m) hv
  change (v * b) ^ m = (-a) ^ m at h
  rw [mul_pow, hm.neg_pow] at h
  constructor
  · intro h'
    rw [h', one_mul] at h
    rw [h, add_neg_cancel]
  · intro ht
    have ht' : -a ^ m = b ^ m := by linear_combination -ht
    obtain ⟨w, hw⟩ := hb.pow m
    calc
      v ^ m = v ^ m * (b ^ m * ↑w⁻¹) := by rw [←hw]; simp
      _ = -a ^ m * ↑w⁻¹ := by rw [←mul_assoc, h]
      _ = 1 := by rw [ht', ←hw]; simp

theorem simultaneous_period_gcd {G : Type*} [Monoid G] (a b : G) (m k : ℕ) :
    (a ^ m.gcd k = 1 ∧ b ^ m.gcd k = 1) ↔
      (a ^ m = 1 ∧ b ^ m = 1) ∧ (a ^ k = 1 ∧ b ^ k = 1) := by
  simp only [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
  tauto

theorem signed_offset {K : Type*} [Field K] {a : K} {n j : ℕ}
    (ha : a ≠ 1) (hp : a ^ (n + j) = 1) :
    a ^ j * (∑ i ∈ range n, a ^ i) = -(∑ i ∈ range j, a ^ i) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr ha)
  rw [mul_assoc, geom_sum_mul, neg_mul, geom_sum_mul, pow_add] at *
  calc
    a ^ j * (a ^ n - 1) = a ^ n * a ^ j - a ^ j := by ring
    _ = -(a ^ j - 1) := by rw [hp]; ring

theorem signed_offset_two_roots {K : Type*} [Field K] {a b : K} {n j : ℕ}
    (ha : a ≠ 1) (hb : b ≠ 1)
    (hpa : a ^ (n + j) = 1) (hpb : b ^ (n + j) = 1) :
    (a * b) ^ j * ((∑ i ∈ range n, a ^ i) * (∑ i ∈ range n, b ^ i)) =
      (∑ i ∈ range j, a ^ i) * (∑ i ∈ range j, b ^ i) := by
  rw [mul_pow, mul_mul_mul_comm, signed_offset ha hpa, signed_offset hb hpb, neg_mul_neg]

theorem offsetTwoConstant {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hs : a + b = -(3 / 2)) (hp : a * b = 3) :
    (1 + a) * (1 + b) = 5 / 2 := by
  calc
    (1 + a) * (1 + b) = 1 + (a + b) + a * b := by ring
    _ = 5 / 2 := by rw [hs, hp]; field_simp; ring

theorem offsetThreeConstant {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hs : a + b = -(3 / 2)) (hp : a * b = 3) :
    (1 + a + a^2) * (1 + b + b^2) = 13 / 4 := by
  have ha : a ^ 2 = -(3 / 2) * a - 3 := by linear_combination a * hs - hp
  have hb : b ^ 2 = -(3 / 2) * b - 3 := by linear_combination b * hs - hp
  have ha' : 1 + a + a ^ 2 = -2 - a / 2 := by rw [ha]; field_simp; ring
  have hb' : 1 + b + b ^ 2 = -2 - b / 2 := by rw [hb]; field_simp; ring
  have h4 : (4 : K) ≠ 0 := by
    convert mul_ne_zero h2 h2 using 1
    ring
  rw [ha', hb']
  calc
    (-2 - a/2) * (-2 - b/2) = 4 + (a+b) + a*b/4 := by field_simp; ring
    _ = 13/4 := by rw [hs, hp]; field_simp; ring

theorem depth_one_cofactor {n p d r k : ℕ} (hd : 5 ≤ d)
    (hn : n + 1 = 2 * d * r) (hp : p = 2 * d * k + 1) :
    (3 * p ≤ n ∧ n < 4 * p) ↔ (3 * k < r ∧ r ≤ 4 * k) := by
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · by_contra! h
      have H := Nat.mul_le_mul_left (2 * d) h
      nlinarith
    · by_contra! h
      have H := Nat.mul_le_mul_left (2 * d) (show 4 * k + 1 ≤ r by omega)
      nlinarith
  · rintro ⟨hl, hu⟩
    have H := Nat.mul_le_mul_left (2 * d) (show 3 * k + 1 ≤ r by omega)
    have H' := Nat.mul_le_mul_left (2 * d) hu
    exact ⟨by nlinarith, by nlinarith⟩

theorem deep_cofactor_lower_bound {n p d r k e : ℕ}
    (_hd : 5 ≤ d) (hk : 3 ≤ k) (he : 2 ≤ e) (hl : 3 * p ^ e ≤ n)
    (hn : n + 1 = 2 * d * r) (hp : p = 2 * d * k + 1) :
    54 * d + 18 < r := by
  have hp0 : 0 < p := by omega
  have h1 := Nat.mul_le_mul_left (2 * d) hk
  have h2 : 6 * d + 1 ≤ p := by omega
  have h3 := Nat.pow_le_pow_left h2 2
  have h4 : p ^ 2 ≤ p ^ e := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add]
    exact Nat.le_mul_of_pos_right _ (pow_pos hp0 _)
  by_contra! hh
  have h5 := Nat.mul_le_mul_left (2 * d) hh
  nlinarith

end Yamamura.Research.ThirdBandInverseTrace
