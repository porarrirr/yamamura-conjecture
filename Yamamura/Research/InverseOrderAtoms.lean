import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic interfaces for the degree-adaptive inverse-order Band-2 selector.
The valuation parity of all integer cyclotomic atoms and the connection to
the full discriminant are proved in the companion note, not assumed here. -/

open Finset

namespace Yamamura.Research.InverseOrderAtoms

theorem twoPow_add_one_mod8 {d : ℕ} (h : 3 ≤ d) :
    (2 : ZMod 8) ^ d + 1 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have hz : (2 : ZMod 8) ^ 3 = 0 := by decide
  rw [hz, zero_mul, zero_add]

theorem atom_mod8_from_mobius_quotient (a u v : ZMod 8)
    (h : a * v = u) (hv : v = 1 ∨ v = 3) :
    a = u * v := by
  have hvv : v * v = 1 := by rcases hv with rfl | rfl <;> decide
  calc
    a = (a * v) * v := by rw [mul_assoc, hvv, mul_one]
    _ = u * v := by rw [h]

theorem neg_primitive_odd {K : Type*} [Field K] {x : K} {d : ℕ}
    (h : IsPrimitiveRoot x (2 * d)) (hd : Odd d)
    (hm : x ^ d = -1) : IsPrimitiveRoot (-x) d := by
  refine ⟨?_, ?_⟩
  · rw [hd.neg_pow, hm, neg_neg]
  · intro k hk
    have he : x ^ (2 * k) = 1 := by
      calc
        x ^ (2 * k) = ((-x) ^ 2) ^ k := by rw [neg_sq, pow_mul]
        _ = ((-x) ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 k]
        _ = 1 := by rw [hk, one_pow]
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (h.pow_eq_one_iff_dvd _ |>.mp he)

theorem atom_root_exact_order {K : Type*} [Field K] {d : ℕ}
    [NeZero ((2 * d : ℕ) : K)] {x : K}
    (h : (Polynomial.cyclotomic (2 * d) K).IsRoot x)
    (hd : Odd d) (hd0 : 0 < d) : IsPrimitiveRoot (-x) d := by
  have hp := Polynomial.isRoot_cyclotomic_iff.mp h
  apply neg_primitive_odd hp hd
  have hsq : (x ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm d 2, hp.pow_eq_one]
  rcases (sq_eq_one_iff.mp hsq) with he | he
  · have hf := (hp.pow_eq_one_iff_dvd d).mp he
    have hl := Nat.le_of_dvd hd0 hf
    omega
  · exact he

theorem inverse_offset_geometric {K : Type*} [Field K] {x : K}
    {n j : ℕ} (hx : x ≠ 1) (hp : x ^ (n + j) = 1) :
    x ^ j * (∑ i ∈ range n, x ^ i) = -(∑ i ∈ range j, x ^ i) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  rw [mul_assoc, geom_sum_mul, neg_mul, geom_sum_mul]
  rw [pow_add] at hp
  calc
    x ^ j * (x ^ n - 1) = x ^ n * x ^ j - x ^ j := by ring
    _ = -(x ^ j - 1) := by rw [hp]; ring

theorem inverse_offset_geometric_not_square {K : Type*} [Field K] {x : K}
    {n j : ℕ} (hx : x ≠ 1) (hp : x ^ (n + j) = 1)
    (hs : IsSquare x) (hh : ¬ IsSquare (-(∑ i ∈ range j, x ^ i))) :
    ¬ IsSquare (∑ i ∈ range n, x ^ i) := by
  intro h
  exact hh (inverse_offset_geometric hx hp ▸ ((hs.pow _).mul h))

theorem inverse_geometric_sum {K : Type*} [Field K] {n : ℕ}
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hp : (-2 : K) ^ (n + 1) = 1) :
    (∑ i ∈ range n, (-2 : K) ^ i) = (2 : K)⁻¹ := by
  have h := geom_sum_mul (-2 : K) n
  rw [pow_succ] at hp
  have hh : (-2 : K) ^ n = -(2 : K)⁻¹ := by
    apply (eq_div_iff (show (-2 : K) ≠ 0 by exact neg_ne_zero.mpr h2)).2 at hp
    simpa using hp
  have hne : (-2 : K) - 1 ≠ 0 := by
    convert neg_ne_zero.mpr h3 using 1
    ring
  apply (mul_right_cancel₀ hne)
  rw [h, hh]
  field_simp
  ring

theorem inverse_geometric_not_square {p n : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 3) (hp3 : p ≠ 3)
    (hp : (-2 : ZMod p) ^ (n + 1) = 1) :
    ¬ IsSquare (∑ i ∈ range n, (-2 : ZMod p) ^ i) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h0
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with he | he
    · exact (Fact.out : Nat.Prime p).ne_one he
    · exact hp2 he
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    intro h0
    have hdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with he | he
    · exact (Fact.out : Nat.Prime p).ne_one he
    · exact hp3 he
  rw [inverse_geometric_sum h2 h3 hp, isSquare_inv, ZMod.exists_sq_eq_two_iff hp2]
  omega

theorem odd_order_sector {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hd : Odd d) (h : (-2 : ZMod p) ^ d = 1) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  obtain ⟨k, rfl⟩ := hd
  use (-2 : ZMod p) ^ (k + 1)
  rw [← pow_add]
  have hh : k + 1 + (k + 1) = (2 * k + 1) + 1 := by omega
  rw [hh, pow_succ, h, one_mul]

theorem product_of_sectors (xs : List (ZMod 8))
    (hx : ∀ x ∈ xs, x = 1 ∨ x = 3) :
    xs.prod = (3 : ZMod 8) ^ xs.count 3 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => hx y (by simp [hy]))
    rcases hx x (by simp) with rfl | rfl
    · have h13 : (1 : ZMod 8) ≠ 3 := by decide
      simp [h13, ht]
    · simp [ht, pow_succ, mul_comm]

theorem bandTwo_depth_one_cofactor {n d r p k : ℕ}
    (hd : 5 ≤ d) (hn : n + 1 = 2 * d * r)
    (hp : p = 2 * d * k + 1) (hl : 2 * p ≤ n) (hu : n < 3 * p) :
    2 * k < r ∧ r ≤ 3 * k := by
  constructor
  · by_contra! h
    have H := Nat.mul_le_mul_left (2 * d) h
    nlinarith
  · by_contra! h
    have H := Nat.mul_le_mul_left (2 * d) (show 3 * k + 1 ≤ r by omega)
    nlinarith

theorem depth_one_from_cofactor_bounds {n d r p k : ℕ}
    (hd : 5 ≤ d) (hn : n + 1 = 2 * d * r)
    (hp : p = 2 * d * k + 1) (hl : 2 * k < r) (hu : r ≤ 3 * k) :
    2 * p ≤ n ∧ n < 3 * p := by
  have h1 := Nat.mul_le_mul_left (2 * d) (show 2 * k + 1 ≤ r by omega)
  have h2 := Nat.mul_le_mul_left (2 * d) hu
  constructor <;> nlinarith

theorem inverse_atom_bad_cofactor {n d r p k e : ℕ}
    (hd : 5 ≤ d) (hk : k % 4 = 1)
    (hn : n + 1 = 2 * d * r) (hp : p = 2 * d * k + 1)
    (hr : r = 1 ∨ r = 5 ∨ r = 17) (he : 1 ≤ e) :
    ¬ (2 * p ^ e ≤ n ∧ n < 3 * p ^ e) := by
  rintro ⟨hl, hu⟩
  by_cases h : e = 1
  · subst e
    simp only [pow_one] at hl hu
    have H := bandTwo_depth_one_cofactor hd hn hp hl hu
    omega
  · have he2 : 2 ≤ e := by omega
    have hk1 : 1 ≤ k := by omega
    have hdl := Nat.mul_le_mul_left (2 * d) hk1
    have hp0 : 0 < p := by omega
    have hps : p ^ 2 ≤ p ^ e := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he2
      rw [pow_add]
      exact Nat.le_mul_of_pos_right _ (pow_pos hp0 _)
    have hdpp : 2 * d + 1 ≤ p := by omega
    have hs := Nat.pow_le_pow_left hdpp 2
    have hr17 : r ≤ 17 := by omega
    have hR := Nat.mul_le_mul_left (2 * d) hr17
    have hd2 : 5 * d ≤ d * d := Nat.mul_le_mul_right d hd
    nlinarith

end Yamamura.Research.InverseOrderAtoms
