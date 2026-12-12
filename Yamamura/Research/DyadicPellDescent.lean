module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace Yamamura.Research.DyadicPellDescent

private theorem small (x y : ℤ) (hx : 0 ≤ x) (hx' : x ≤ 85)
    (hy : 0 ≤ y) (hy' : y ≤ 8) (h : x^2 - 114*y^2 = -15) :
    y % 4 = 2 := by
  interval_cases y <;> interval_cases x <;> norm_num at *

/-- Every positive-y solution of the exceptional negative Pell equation
has y of exact 2-adic valuation one. No Pell orbit classification is used. -/
theorem pell_y_mod_four (y : ℕ) (x : ℤ) (hx : 0 ≤ x)
    (h : x^2 - 114*(y:ℤ)^2 = -15) : (y:ℤ)%4 = 2 := by
  induction y using Nat.strong_induction_on generalizing x with
  | ind y ih =>
    by_cases hy : y ≤ 8
    · have hiy : (y:ℤ) ≤ 8 := by omega
      have hbound : x ≤ 85 := by
        by_contra! H
        have H1 := mul_nonneg (show 0 ≤ x-86 by omega) (show 0 ≤ x+86 by omega)
        have H2 := mul_nonneg (show 0 ≤ 8-(y:ℤ) by omega) (show 0 ≤ 8+(y:ℤ) by omega)
        nlinarith only [h,H1,H2]
      exact small x y hx hbound (by omega) hiy h
    · let z : ℤ := 1025*(y:ℤ)-96*x
      let w : ℤ := 1025*x-10944*(y:ℤ)
      have hz0 : 0 < z := by
        dsimp [z]
        by_contra! H
        have H1 := mul_nonneg (show 0 ≤ 96*x-1025*(y:ℤ) by omega)
          (show 0 ≤ 96*x+1025*(y:ℤ) by omega)
        nlinarith only [h,H1,sq_nonneg (y:ℤ)]
      have hzlt : z < y := by
        dsimp [z]
        by_contra! H
        have H1 := mul_nonneg (show 0 ≤ 1024*(y:ℤ)-96*x by omega)
          (show 0 ≤ 1024*(y:ℤ)+96*x by omega)
        have H2 := mul_nonneg (show 0 ≤ (y:ℤ)-9 by omega) (show 0 ≤ (y:ℤ)+9 by omega)
        nlinarith only [h,H1,H2]
      have hzcast : (z.toNat:ℤ) = z := Int.toNat_of_nonneg hz0.le
      have hzNat : z.toNat < y := by omega
      have hnorm : w^2 - 114*z^2 = -15 := by
        dsimp [w,z]
        linear_combination h
      have hm := ih z.toNat hzNat |w| (abs_nonneg w)
        (by rw [sq_abs,hzcast]; exact hnorm)
      rw [hzcast] at hm
      dsimp [z] at hm
      omega

/-- The exceptional Pell equation with a power-of-two parameter has
no solution once the exponent is at least two. -/
theorem no_large_two_power (e : ℕ) (he : 2 ≤ e) (x : ℤ) (hx : 0 ≤ x) :
    x^2 - 114*((2^e:ℕ):ℤ)^2 ≠ -15 := by
  intro h
  have H := pell_y_mod_four (2^e) x hx h
  obtain ⟨k, rfl⟩ : ∃ k, e = 2+k := ⟨e-2, by omega⟩
  simp [pow_add, pow_succ] at H

/-- This is the unshifted exponent equation from the ninth harmonic digit. -/
theorem exceptional_equation_impossible (d : ℕ) (hd : 5 ≤ d) (s : ℤ)
    (hs : 0 ≤ s) : 3*s^2 + 5 ≠ 19*(2:ℤ)^d := by
  intro h
  by_cases he : d % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r, d = 2*r := ⟨d/2, by omega⟩
    have H := (show Int.ModEq 3 (4:ℤ) 1 by decide).pow r
    have H1 : ((4:ℤ)^r)%3=1 := by simpa [Int.ModEq] using H
    rw [pow_mul] at h
    norm_num at h
    omega
  · obtain ⟨r, rfl⟩ : ∃ r, d = 2*r+1 := ⟨d/2, by omega⟩
    apply no_large_two_power r (by omega) (3*s) (by omega)
    push_cast
    rw [pow_add,pow_mul] at h
    norm_num at h
    have H : ((2:ℤ)^r)^2 = ((4:ℤ)^r) := by
      rw [← pow_mul,Nat.mul_comm r 2,pow_mul]
      norm_num
    rw [H]
    nlinarith only [h]

end Yamamura.Research.DyadicPellDescent
