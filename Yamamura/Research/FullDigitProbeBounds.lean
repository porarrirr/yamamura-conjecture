module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Arithmetic components of a limitation of the full-digit selector:
one candidate per exponent, and the finite sieve's affine lower bound. The
analytic densities are separate paper arguments. -/

public section
namespace Yamamura.Research.FullDigitProbeBounds

theorem full_digit_implies_floor_root {n a p : ℕ} (hp : 0 < p)
    (hl : (p-1)*p^a ≤ n) (hu : n < p^(a+1)) :
    (p-1)^(a+1) ≤ n ∧ n < p^(a+1) := by
  refine ⟨?_,hu⟩
  rw [pow_succ,mul_comm]
  exact (Nat.mul_le_mul_left (p-1) (Nat.pow_le_pow_left (by omega : p-1 ≤ p) a)).trans hl

theorem full_digit_unique {n a p r : ℕ}
    (hp : 0 < p) (hr : 0 < r)
    (hlp : (p-1)*p^a ≤ n) (hup : n < p^(a+1))
    (hlr : (r-1)*r^a ≤ n) (hur : n < r^(a+1)) : p = r := by
  have hp0 := (full_digit_implies_floor_root hp hlp hup).1
  have hr0 := (full_digit_implies_floor_root hr hlr hur).1
  rcases lt_trichotomy p r with h | h | h
  · have h' := Nat.pow_le_pow_left (show p ≤ r-1 by omega) (a+1)
    omega
  · exact h
  · have h' := Nat.pow_le_pow_left (show r ≤ p-1 by omega) (a+1)
    omega

theorem full_digit_exponent_ge_two {q p a : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hq2 : q ≠ 2) (hp2 : p ≠ 2)
    (hl : (p-1)*p^a ≤ q^2) (hu : q^2 < p^(a+1)) : 2 ≤ a := by
  have qo := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have po := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  by_contra! h
  interval_cases a
  · simp only [pow_zero,mul_one] at hl
    norm_num at hu
    have he : p = q^2+1 := by omega
    have hsq := Nat.odd_iff.mp ((hq.odd_of_ne_two hq2).pow (n:=2))
    omega
  · simp only [pow_one] at hl
    have hlt : q < p := (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hu
    have hgap : q+2 ≤ p := by omega
    have h1 := Nat.mul_le_mul (show q+1 ≤ p-1 by omega) hgap
    nlinarith [hq.pos]

theorem finite_rejection_bound (k : ℕ) :
    (3 - (k : ℚ)) / 4 ≤ 1 / (2 : ℚ)^k := by
  by_cases h : k < 3
  · interval_cases k <;> norm_num
  · have h' : (3 : ℚ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (by norm_num))
      (div_nonneg zero_le_one (pow_nonneg (by norm_num) _))

end Yamamura.Research.FullDigitProbeBounds
