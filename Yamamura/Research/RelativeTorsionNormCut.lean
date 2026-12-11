module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Defs

public section

namespace Yamamura.Research.RelativeTorsionNormCut

/-- Cancel a coprime factor in the order test for a power of a group element. -/
theorem relativeNormOne {G : Type*} [Group G] (x : G) {A B : Nat}
    (hA : Nat.Coprime (orderOf x) A) (h : x^(A*B) = 1) : x^B = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact hA.dvd_of_dvd_mul_left (orderOf_dvd_iff_pow_eq_one.mpr h)

theorem reciprocalPair {G : Type*} [Group G] (x : G) {A : Nat}
    (h : x^(A+1) = 1) : x^A = x⁻¹ := by
  have h' : x^A * x = 1 := by simpa [pow_succ] using h
  calc
    x^A = (x^A * x) * x⁻¹ := by simp [mul_assoc]
    _ = x⁻¹ := by simp [h']

/-- The cyclotomic exponents left by the finite replay, before the order test. -/
theorem survivingCyclotomicExponents :
    1666211^2 + 1666211 + 1 = (4099 : Nat) * 20479 * 33073 ∧
    29^2 + 29 + 1 = (13 : Nat) * 67 ∧
    356749^4 + 356749^3 + 356749^2 + 356749 + 1 =
      (163021 : Nat) * 20783531 * 4780676851 := by
  decide

end Yamamura.Research.RelativeTorsionNormCut
