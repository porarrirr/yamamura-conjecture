module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.TameExteriorNormCut

open Finset

/-- The product of all conjugates in an orbit whose ratio is a unit modulo
the multiplicative order of the orbit representative. -/
theorem orbit_product_one {K : Type*} [CommMonoid K] {x : K}
    {p d f : ℕ} (hx : x ^ d = 1)
    (hd : d ∣ ∑ i ∈ range f, p ^ i) :
    (∏ i ∈ range f, x ^ (p ^ i)) = 1 := by
  rw [prod_pow_eq_pow_sum]
  obtain ⟨u, hu⟩ := hd
  rw [hu, pow_mul, hx, one_pow]

/-- Geometric period, over the exponent residue ring. -/
theorem exponent_sum_zero {R : Type*} [CommRing R] {r : R} {f : ℕ}
    (hr : r ^ f = 1) (hunit : IsUnit (r - 1)) :
    ∑ i ∈ range f, r ^ i = 0 := by
  have h := geom_sum_mul r f
  rw [hr, sub_self] at h
  exact hunit.mul_left_cancel (by simpa [mul_comm] using h)

/-- Positive modulus factors strictly exceed one even after selecting a
proper, but nonempty, subset. -/
theorem subset_product_gt_one {ι M : Type*} [CommMonoid M]
    [PartialOrder M] [IsOrderedCancelMonoid M] [MulLeftStrictMono M] {s : Finset ι} {u : ι → M}
    (hs : s.Nonempty) (hu : ∀ i ∈ s, 1 < u i) :
    1 < ∏ i ∈ s, u i :=
  Finset.one_lt_prod hu hs

/-- At the b-th leading band the degree of the nonzero-root polynomial is b-1.
In the order-jump sector for a prime-square degree this is too small. -/
theorem square_band_lt {q p b : ℕ} (hqp : q < p)
    (hq : 0 < q) (hb : b * p ≤ q ^ 2) : b < q := by
  by_contra! h
  have h₁ := Nat.mul_le_mul_right p h
  have h₂ := Nat.mul_lt_mul_of_pos_left hqp hq
  rw [pow_two] at hb
  exact (not_lt_of_ge (h₁.trans hb)) h₂

/-- An elementary quantitative form of the determinant bound. -/
theorem triangular_le_pow (b : ℕ) : b * (b + 1) ≤ 2 * 2 ^ b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    by_cases hb : b < 2
    · interval_cases b <;> norm_num
    · rw [pow_succ]
      have h : (b + 1) * (b + 2) ≤ (b + 1) * (2 * b) :=
        Nat.mul_le_mul_left _ (by omega)
      have h' : (b + 1) * (2 * b) = 2 * (b * (b + 1)) := by ring
      calc
        (b + 1) * (b + 1 + 1) ≤ (b + 1) * (2 * b) := h
        _ = 2 * (b * (b + 1)) := h'
        _ ≤ 2 * (2 * 2 ^ b) := Nat.mul_le_mul_left 2 ih
        _ = 2 * (2 ^ b * 2) := by ring

/-- The odd-orbit control is at a strict third-quartile degree in band six. -/
theorem cubic_control_arithmetic :
    6 * 29 ^ 6 ≤ 60099 ^ 2 ∧ 60099 ^ 2 < 7 * 29 ^ 6 ∧
    3 * 2 ^ 31 ≤ 2 * 60099 ^ 2 ∧ 4 * 60099 ^ 2 < 7 * 2 ^ 31 ∧
    29 ^ 3 % 871 = 1 ∧ 29 % 871 ≠ 1 ∧ 29 ^ 2 % 871 ≠ 1 := by
  norm_num

end Yamamura.Research.TameExteriorNormCut
