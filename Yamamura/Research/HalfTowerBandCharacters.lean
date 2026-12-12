module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Yamamura.Research.HalfTowerBandCharacters

open scoped BigOperators

theorem inverse_geometric_ratio {K : Type*} [Field K] (x : K) (s : Nat)
    (hx : x ≠ 0) (h1 : x ≠ 1) (hinv : x ^ s = x⁻¹) :
    (x ^ s - 1) / (x - 1) = -x⁻¹ := by
  rw [hinv]
  field_simp [sub_ne_zero.mpr h1]
  ring

theorem telescope_ratio {K : Type*} [Field K] (f : Nat → K)
    (h : ∀ i, f i ≠ 0) (a : Nat) :
    (∏ j ∈ Finset.range a, f (j+1) / f j) = f a / f 0 := by
  induction a with
  | zero => simp [h]
  | succ a ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [h]

theorem half_tower_word {K : Type*} [CommRing K] (x : K) (k : Nat) :
    (-1 : K)^k * x^k = (-x)^k := by
  rw [← mul_pow, neg_one_mul]

theorem even_word_square {K : Type*} [CommRing K] (x : K) (m : Nat) :
    (-x)^(2*m) = ((-x)^m)^2 := by
  rw [Nat.mul_comm, pow_mul]

theorem odd_word_sign {K : Type*} [CommRing K] (x : K) (m : Nat)
    (h : x^(2*m+1) = 1) : (-x)^(2*m+1) = -1 := by
  rw [← half_tower_word, h, mul_one, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

theorem band11_two (x : ZMod 11) : 1+6*x = 6*(x-9) := by
  have h : (-54 : ZMod 11) = 1 := by decide +kernel
  calc
    1 + 6*x = -54 + 6*x := by rw [h]
    _ = 6*(x-9) := by ring
theorem band11_three (x : ZMod 11) :
    1+6*x+4*x^2 = (1-x)*(1-4*x) := by
  have h : (-5 : ZMod 11) = 6 := by decide +kernel
  calc
    1+6*x+4*x^2 = 1+(-5)*x+4*x^2 := by rw [h]
    _ = (1-x)*(1-4*x) := by ring

theorem band11_roots : ((9 : ZMod 11)^5 = 1 ∧ (3 : ZMod 11)^5 = 1) := by
  decide +kernel

theorem band43_root : (41 : ZMod 43)^7 = 1 := by decide +kernel

theorem mark_three_words : ∀ x : ZMod 12,
    (((x.val % 4 = 3) ∧ (x.val % 3 = 1)) ∨
     ((x.val % 4 = 1) ∧ (x.val % 3 = 2))) →
    x = 5 ∨ x = 7 := by decide +kernel

theorem no_small_inert_239 : ∀ k : Fin 78, k.val % 24 = 6 →
    (((k.val : ZMod 11)*9-1)^5 ≠ -1) := by decide +kernel

theorem no_small_split_83 : ∀ k : Fin 42, k.val % 12 = 6 →
    (((k.val : ZMod 7)+1)^3 ≠ 1) := by decide +kernel

end Yamamura.Research.HalfTowerBandCharacters
