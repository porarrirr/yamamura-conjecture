module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace Yamamura.Research.ComplementaryRootEdge

/-- The square relation forces the second Frobenius to satisfy a binomial identity. -/
theorem powerConstraint {R : Type*} [CommMonoid R]
    (x r t : R) (p c : ℕ) (h : c ≤ p)
    (hx : x ^ ((p - c) ^ 2) = 1) (hr : x ^ p = r) (ht : r ^ p = t) :
    t * x ^ (c ^ 2) = r ^ (2 * c) := by
  have hp : p - c + c = p := Nat.sub_add_cancel h
  have he : (p - c) ^ 2 + p * (2 * c) = p * p + c ^ 2 := by
    calc
      _ = (p - c) ^ 2 + (p - c + c) * (2 * c) := by rw [hp]
      _ = (p - c + c) * (p - c + c) + c ^ 2 := by ring
      _ = _ := by rw [hp]
  calc
    t * x ^ (c ^ 2) = x ^ (p * p + c ^ 2) := by rw [← ht, ← hr, ← pow_mul, ← pow_add]
    _ = x ^ ((p - c) ^ 2) * (x ^ p) ^ (2 * c) := by rw [← he, pow_add, pow_mul x]
    _ = r ^ (2 * c) := by rw [hx, hr, one_mul]

/-- A return in the residue field constrains every torsion order. -/
theorem squareZeroReturn {R : Type*} [CommRing R]
    (u v : R) (f : ℕ) (h : (u - v) ^ 2 = 0) (hu : u ^ f = 1) :
    (v ^ f - 1) ^ 2 = 0 := by
  obtain ⟨a, ha⟩ : u - v ∣ u ^ f - v ^ f := sub_dvd_pow_sub_pow u v f
  have hh : v ^ f - 1 = -(u - v) * a := by rw [neg_mul, ← ha, hu]; ring
  rw [hh, mul_pow, neg_sq, h, zero_mul]

/-- For a reflection pair one can cut in the variable x(1-x). -/
theorem reflectionSplit {R : Type*} [Field R] (x e o : R) (htwo : (2 : R) ≠ 0)
    (hx : 2 * x - 1 ≠ 0) (h₁ : e + (2 * x - 1) * o = 0)
    (h₂ : e - (2 * x - 1) * o = 0) : e = 0 ∧ o = 0 := by
  have h₃ : 2 * e = 0 := by linear_combination h₁ + h₂
  have h₄ : e = 0 := (mul_eq_zero.mp h₃).resolve_left htwo
  exact ⟨h₄, (mul_eq_zero.mp (by simpa only [h₄, zero_add] using h₁)).resolve_left hx⟩

/-- Offset two: both reflected rational maps use the same denominator. -/
theorem offsetTwoSum {R : Type*} [CommRing R] (x : R) :
    x ^ 3 * (6 * x ^ 2 - 15 * x + 11) +
      (1 - x) ^ 3 * (6 * x ^ 2 + 3 * x + 2) = 3 * x ^ 2 - 3 * x + 2 := by
  ring

/-- The cleared offset-two eliminant, with the extraneous x³ factor removed. -/
theorem offsetTwoEliminant {R : Type*} [CommRing R] (x : R) :
    let u := 6 * x ^ 2 - 15 * x + 11
    let d := 3 * x ^ 2 - 3 * x + 2
    let p := x ^ 3 * u
    x * d * (6 * p ^ 2 - 15 * p * d + 11 * d ^ 2) -
      u * (3 * p ^ 2 - 3 * p * d + 2 * d ^ 2) =
      2 * (324 * x ^ 13 - 2268 * x ^ 12 + 7479 * x ^ 11 - 15525 * x ^ 10 +
        22158 * x ^ 9 - 22158 * x ^ 8 + 15954 * x ^ 7 - 9390 * x ^ 6 +
        5526 * x ^ 5 - 3102 * x ^ 4 + 1443 * x ^ 3 - 633 * x ^ 2 + 236 * x - 44) := by
  dsimp
  ring

/-- Composition and cancellation suffice to produce the cleared equation. -/
theorem offsetTwoFromMap {R : Type*} [Field R] (x r t u d p : R)
    (hx : x ≠ 0) (hr : r ≠ 0)
    (hp : p = x ^ 3 * u) (hd : d * r = p)
    (ht : (3 * r ^ 2 - 3 * r + 2) * t = r ^ 3 * (6 * r ^ 2 - 15 * r + 11))
    (hc : t * x ^ 4 = r ^ 4) :
    x * d * (6 * p ^ 2 - 15 * p * d + 11 * d ^ 2) =
      u * (3 * p ^ 2 - 3 * p * d + 2 * d ^ 2) := by
  have h₁ : r ^ 3 * ((3 * r ^ 2 - 3 * r + 2) * r -
      (6 * r ^ 2 - 15 * r + 11) * x ^ 4) = 0 := by
    linear_combination x ^ 4 * ht - (3 * r ^ 2 - 3 * r + 2) * hc
  have h₂ := (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ hr)
  have h₃ : (3 * p ^ 2 - 3 * p * d + 2 * d ^ 2) * p -
      (6 * p ^ 2 - 15 * p * d + 11 * d ^ 2) * d * x ^ 4 = 0 := by
    rw [← hd]
    linear_combination d ^ 3 * h₂
  have h₄ : x ^ 3 * (x * d * (6 * p ^ 2 - 15 * p * d + 11 * d ^ 2) -
      u * (3 * p ^ 2 - 3 * p * d + 2 * d ^ 2)) = 0 := by
    linear_combination -h₃ + (3 * p ^ 2 - 3 * p * d + 2 * d ^ 2) * hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₄).resolve_left (pow_ne_zero _ hx))

theorem complementaryControl :
    (6 * 2 ^ 13 ≤ 4 * (115 : ℕ) ^ 2 ∧ 4 * (115 : ℕ) ^ 2 < 7 * 2 ^ 13) ∧
      (3 : ZMod 11) + 9 = 1 ∧ (3 : ZMod 11) * 9 ≠ 1 ∧
      (3 : ZMod 11) ^ 5 = 1 ∧ (9 : ZMod 11) ^ 5 = 1 := by decide +kernel

end Yamamura.Research.ComplementaryRootEdge
