module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.CubicTwoCollisionCuts

def cubic {R : Type*} [CommRing R] (u v w y : R) : R :=
  u^3+y*v^3+y^2*w^3-3*y*u*v*w

/-- The integral lift of a cubic relative norm to a first jet. -/
theorem cubic_jet {R : Type*} [CommRing R] (u v w a b c y t : R) :
    cubic (u+t*a) (v+t*b) (w+t*c) y =
      cubic u v w y +
      t*(3*(u^2*a+y*v^2*b+y^2*w^2*c-y*(a*v*w+u*b*w+u*v*c))) +
      t^2*(3*(u*a^2+y*v*b^2+y^2*w*c^2-y*(a*b*w+a*v*c+u*b*c)) +
        t*cubic a b c y) := by
  unfold cubic
  ring

open Polynomial in
/-- A pencil with two zero factors has zero constant and first coefficients. -/
theorem two_zero_contacts {R : Type*} [CommSemiring R] {P Q : R[X]}
    (h : P = X * (X * Q)) : P.coeff 0 = 0 ∧ P.coeff 1 = 0 := by
  rw [h]
  exact ⟨coeff_X_mul_zero _, by rw [coeff_X_mul _ 0, coeff_X_mul_zero]⟩

open Polynomial in
/-- At a unique zero root, the first jet weighted by x is x times the
    unweighted first jet. This identity works also over Z/p^e. -/
theorem unique_contact_weighted_jet {R : Type*} [CommSemiring R]
    (K : R[X]) (x : R) : ((C x * X) * K).coeff 1 = x * (X * K).coeff 1 := by
  rw [mul_assoc, coeff_C_mul]

theorem no_square_mod_eight_three (r : ℕ) (hr : r % 8 = 3) : ¬ IsSquare r := by
  rintro ⟨m, rfl⟩
  have hlt : m % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [Nat.mul_mod] at hr
  interval_cases h : m % 8 <;> norm_num at hr

/-- A nonsquare isolated cofactor with no bounded prime factor supplies a
    larger, genuine odd valuation in the whole product. -/
theorem odd_factor_of_nonsquare {r s B : ℕ} (hf : ¬ IsSquare r) (hs : s ≠ 0)
    (hcop : Nat.Coprime r s)
    (hcut : ∀ p, p.Prime → p ∣ r → B < p) :
    ∃ p, p.Prime ∧ B < p ∧ Odd ((r*s).factorization p) := by
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    exact hf ⟨0, by simp⟩
  rw [Nat.isSquare_iff_even_factorization] at hf
  push Not at hf
  obtain ⟨p, hprime, hodd⟩ := hf
  have hpr : p ∣ r := by
    by_contra h
    simp [Nat.factorization_eq_zero_of_not_dvd h] at hodd
  have hps : ¬ p ∣ s := by
    intro h
    have hone : p ∣ 1 := by
      simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hpr h
    exact hprime.ne_one (Nat.dvd_one.mp hone)
  refine ⟨p,hprime,hcut p hprime hpr,?_⟩
  rw [Nat.factorization_mul hr0 hs]
  simpa [Nat.factorization_eq_zero_of_not_dvd hps] using hodd

theorem odd_factor_beyond_bound {r s B : ℕ} (hr : r % 8 = 3) (hs : s ≠ 0)
    (hcop : Nat.Coprime r s) (hcut : ∀ p, p.Prime → p ∣ r → B < p) :
    ∃ p, p.Prime ∧ B < p ∧ Odd ((r*s).factorization p) :=
  odd_factor_of_nonsquare (no_square_mod_eight_three r hr) hs hcop hcut

example : (45205291 : ℕ) % 8 = 3 := by decide

end Yamamura.Research.CubicTwoCollisionCuts
