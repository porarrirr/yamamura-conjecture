module

public import Yamamura.Target
import all Yamamura.Target
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NormNum

public noncomputable section

open Polynomial
namespace Yamamura.Research.StructuralOdd

set_option maxRecDepth 5000 in
/-- The numerator of the exact rational evaluation has one factor of 751,
while the denominator is a unit. This is the first local input at the
degree-25 double residue 80; it does not itself produce a Hensel factor. -/
theorem truncatedLog_25_at_80_valuation :
    padicValRat 751 ((truncatedLog 25).eval 80) = 1 := by
  let N : ℕ := 1024728363935777559320096032846365200903638072050855941
  let D : ℕ := 66927861
  have he : (truncatedLog 25).eval 80 = (N : ℚ) / (D : ℚ) := by
    unfold Yamamura.truncatedLog N D
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hp : Nat.Prime 751 := by decide
  let : Fact (Nat.Prime 751) := ⟨hp⟩
  have hN : N ≠ 0 := by decide
  have hdvd : (751 : ℕ) ^ 1 ∣ N := by decide
  have hndvd : ¬ (751 : ℕ) ^ 2 ∣ N := by decide
  have hd : ¬ (751 : ℕ) ∣ D := by decide
  have h1 := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hN).mp hdvd
  have h2 : ¬ 2 ≤ multiplicity 751 N := fun h =>
    hndvd ((Nat.pow_dvd_iff_le_multiplicity hp.ne_one hN).mpr h)
  have hm : multiplicity 751 N = 1 := by omega
  have hz : multiplicity 751 D = 0 := by
    exact multiplicity_eq_zero_of_not_dvd hd
  rw [he, padicValRat.div (by positivity) (by positivity), padicValRat.of_nat,
    padicValRat.of_nat, hm, hz]
  norm_num

set_option maxRecDepth 5000 in
/-- The first derivative vanishes modulo 751 at the double residue. -/
theorem truncatedLog_25_derivative_at_80_valuation :
    padicValRat 751 ((truncatedLog 25).derivative.eval 80) = 1 := by
  let N : ℕ := 4782143273792045786021265822784810126582278481
  have he : (truncatedLog 25).derivative.eval 80 = (N : ℚ) := by
    unfold Yamamura.truncatedLog N
    simp only [derivative_add, derivative_one, derivative_C_mul_X_pow,
      eval_add, eval_zero, eval_mul, eval_C, eval_pow, eval_X,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hp : Nat.Prime 751 := by decide
  have hN : N ≠ 0 := by decide
  have hdvd : (751 : ℕ)^1 ∣ N := by decide
  have hndvd : ¬ (751 : ℕ)^2 ∣ N := by decide
  have h1 := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hN).mp hdvd
  have h2 : ¬ 2 ≤ multiplicity 751 N := fun h =>
    hndvd ((Nat.pow_dvd_iff_le_multiplicity hp.ne_one hN).mpr h)
  have hm : multiplicity 751 N = 1 := by omega
  rw [he, padicValRat.of_nat, hm]
  norm_num

set_option maxRecDepth 5000 in
/-- The second derivative is a unit at the same residue. -/
theorem truncatedLog_25_second_derivative_at_80_valuation :
    padicValRat 751 ((truncatedLog 25).derivative.derivative.eval 80) = 0 := by
  let N : ℕ := 1433886313898089677928844736420445441435667361
  have he : (truncatedLog 25).derivative.derivative.eval 80 = (N : ℚ) := by
    unfold Yamamura.truncatedLog N
    simp only [derivative_add, derivative_one, derivative_zero, derivative_C_mul_X_pow,
      eval_add, eval_zero, eval_mul, eval_C, eval_pow, eval_X,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hn : ¬ (751 : ℕ) ∣ N := by decide
  rw [he, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hn]
  norm_num

end Yamamura.Research.StructuralOdd
