module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic.Linarith

/-! Arithmetic kernels for the upper Band-3 support and dyadic ideal argument.
The Linnik construction and the number-field bridge are paper results. -/

public section
namespace Yamamura.Research.Band3UpperSupport

/-- An odd prime square dividing a square minus one divides one of the two
adjacent factors, with the full exponent. -/
theorem prime_square_dvd_adjacent {p q : ℕ} (hp : 1 ≤ p) (hq : q.Prime)
    (hqodd : 2 < q) (h : q ^ 2 ∣ (p - 1) * (p + 1)) :
    q ^ 2 ∣ p - 1 ∨ q ^ 2 ∣ p + 1 := by
  by_cases hl : q ∣ p - 1
  · have hn : ¬ q ∣ p + 1 := by
      intro hr
      have hdiff : (p + 1) - (p - 1) = 2 := by omega
      have hd : q ∣ 2 := hdiff ▸ Nat.dvd_sub hr hl
      exact (Nat.not_le_of_gt hqodd) (Nat.le_of_dvd (by decide) hd)
    exact Or.inl ((((hq.coprime_iff_not_dvd).mpr hn).pow_left 2).dvd_of_dvd_mul_right h)
  · exact Or.inr ((((hq.coprime_iff_not_dvd).mpr hl).pow_left 2).dvd_of_dvd_mul_left h)

/-- The inert inverse-Frobenius possibility cannot have quadratic root
product 3 in an odd characteristic field. -/
theorem inverse_frobenius_impossible {F : Type*} [Field F]
    (x y : F) (p : ℕ) (h31 : (3 : F) ≠ 1) (hprod : x * y = 3)
    (hfrob : x ^ p = y) (horder : x ^ (p + 1) = 1) : False := by
  rw [pow_succ, hfrob, mul_comm y x, hprod] at horder
  exact h31 horder

/-- Only the rational elements can have norm 4 in the quadratic norm form
of discriminant -39. -/
theorem norm_four_second_coordinate_zero {a b : ℤ}
    (h : a ^ 2 + a * b + 10 * b ^ 2 = 4) : b = 0 := by
  by_contra hb
  have hb' : 1 ≤ b ^ 2 := by
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · have hh : b ≤ -1 := by omega
      nlinarith
    · have hh : 1 ≤ b := by omega
      nlinarith
  nlinarith [sq_nonneg (2 * a + b)]

end Yamamura.Research.Band3UpperSupport
