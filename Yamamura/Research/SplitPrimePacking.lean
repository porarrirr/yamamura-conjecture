module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! # Packing signed-depth vectors with different coefficient ranges

Distances are scaled so that the lower bound from the first band is two.
The norm is arbitrary, in particular it can be the weighted sum of absolute
values on a real subspace of the space of prime-ideal depths. -/

public section
namespace Yamamura.Research.SplitPrimePacking

open MeasureTheory Metric Module
open scoped Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A packing bound that retains the dimension of the occupied subspace. -/
theorem unit_balls {A : Type*} [Fintype A] (x : A → E) {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ a, ‖x a‖ ≤ R) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (x a) (x b)) :
    (Fintype.card A : ℝ) ≤ (1 + R) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let U (a : A) := ball (x a) 1
  have hd : Pairwise (Disjoint on U) := by
    intro a b hab
    apply ball_disjoint_ball
    simpa only [one_add_one_eq_two] using hsep a b hab
  have hi : (⋃ a, U a) ⊆ ball (0 : E) (1 + R) := by
    apply Set.iUnion_subset
    intro a
    apply ball_subset_ball'
    rw [dist_zero_right]
    exact add_le_add le_rfl (hx a)
  have hp : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  apply le_of_mul_le_mul_right _ hp
  calc
    (Fintype.card A : ℝ) * μ.real (ball (0 : E) 1) = μ.real (⋃ a, U a) := by
      rw [measureReal_iUnion_fintype hd (fun _ => measurableSet_ball)
        (fun _ => measure_ball_lt_top.ne)]
      simp only [U, μ.addHaar_real_ball_center, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ μ.real (ball (0 : E) (1 + R)) := measureReal_mono hi measure_ball_lt_top.ne
    _ = _ := by
      have h : 0 < 1 + R := by linarith
      rw [measureReal_def, μ.addHaar_ball_of_pos _ h, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg h.le _), measureReal_def]

/-- Use f independently chosen exponents for each conductor. A prime that
contributes at most f dimensions costs only one power after taking f-th roots. -/
theorem box_bound {D : Type*} [Fintype D] {f h : ℕ} (hf : 0 < f)
    (H : D → ℕ) (x : (Fin f → (d : D) → Fin (H d + 1)) → E)
    {R : ℝ} (hR : 0 ≤ R) (hx : ∀ a, ‖x a‖ ≤ R)
    (hsep : ∀ a b, a ≠ b → 2 ≤ dist (x a) (x b))
    (hdim : finrank ℝ E ≤ h * f) :
    ∏ d, ((H d : ℝ) + 1) ≤ (1 + R) ^ h := by
  classical
  have hcard := unit_balls x hR hx hsep
  have hm : (1 + R) ^ finrank ℝ E ≤ (1 + R) ^ (h * f) :=
    pow_le_pow_right₀ (by linarith) hdim
  have hpow : (∏ d, ((H d : ℝ) + 1)) ^ f ≤ ((1 + R) ^ h) ^ f := by
    rw [← pow_mul]
    simpa only [Fintype.card_fun, Fintype.card_pi, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_prod, Nat.cast_add, Nat.cast_one] using hcard.trans hm
  exact le_of_pow_le_pow_left₀ hf.ne' (pow_nonneg (by linarith) _) hpow

end Yamamura.Research.SplitPrimePacking
