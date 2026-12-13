module

public import Mathlib.Data.Nat.Factorization.Basic

/-! # Detecting a nonsquare after removal of internal pairs and common depth -/

public section
namespace Yamamura.Research.ResidualParity

/-- No squarefreeness of the two residual norms is required. -/
theorem residual_criterion {a b r s : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    ¬ IsSquare ((a * a * r) * (b * b * s)) ↔
      ∃ p : ℕ, p.Prime ∧
        (Odd ((r / r.gcd s).factorization p) ∨ Odd ((s / r.gcd s).factorization p)) := by
  rw [Nat.isSquare_iff_even_factorization, not_forall]
  apply exists_congr
  intro p
  rw [Classical.not_imp_iff_and_not]
  apply and_congr_right
  intro _
  simp only [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha ha) hr)
      (mul_ne_zero (mul_ne_zero hb hb) hs),
    Nat.factorization_mul (mul_ne_zero ha ha) hr,
    Nat.factorization_mul (mul_ne_zero hb hb) hs,
    Nat.factorization_mul ha ha, Nat.factorization_mul hb hb,
    Nat.factorization_div (Nat.gcd_dvd_left r s), Nat.factorization_div (Nat.gcd_dvd_right r s),
    Nat.factorization_gcd hr hs, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.inf_apply,
    Nat.even_iff, Nat.odd_iff]
  omega

end Yamamura.Research.ResidualParity
