module

public import Yamamura.Target
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
import all Yamamura.Target
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset

namespace Yamamura.Research.P37CriticalGeometry

variable {K : Type*} [Field K]

/-- Critical polynomial of the fixed truncated logarithm. -/
@[expose] def geom (K : Type*) [Semiring K] (N : ℕ) : K[X] :=
  ∑ i ∈ range N, X^i

theorem geom_mul (N : ℕ) : geom K N * (X-1) = X^N-1 :=
  geom_sum_mul _ _

theorem geom_monic {N : ℕ} (h : 0<N) : (geom K N).Monic :=
  monic_geom_sum_X (by omega)

theorem geom_natDegree {N : ℕ} (h : 0<N) : (geom K N).natDegree = N-1 := by
  have he := congrArg natDegree (geom_mul (K := K) N)
  have hx : (X-1 : K[X]) ≠ 0 := by simpa using (X_sub_C_ne_zero (1:K))
  rw [natDegree_mul (geom_monic (K := K) h).ne_zero hx] at he
  have h1 : (X-1 : K[X]).natDegree = 1 := by simpa using (natDegree_X_sub_C (1:K))
  have h2 : (X^N-1 : K[X]).natDegree = N := by
    simpa only [C_1] using (natDegree_X_pow_sub_C (n := N) (1:K))
  rw [h1,h2] at he
  omega

variable [CharZero K]

theorem geom_separable {N : ℕ} (h : 0<N) : (geom K N).Separable := by
  have hsep : (X^N-C 1 : K[X]).Separable :=
    separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
  exact hsep.of_dvd ⟨X-1,by simpa only [C_1] using (geom_mul (K := K) N).symm⟩

omit [CharZero K] in
theorem geom_eval_one (N : ℕ) : (geom K N).eval 1 = (N : K) := by
  simp [geom]

theorem geom_isRoot_iff {N : ℕ} (h : 0<N) (z : K) :
    (geom K N).IsRoot z ↔ z^N=1 ∧ z≠1 := by
  have hm := congrArg (fun f : K[X] => f.eval z) (geom_mul (K := K) N)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at hm
  constructor
  · intro hz
    change (geom K N).eval z = 0 at hz
    refine ⟨?_,?_⟩
    · rw [hz,zero_mul] at hm
      exact sub_eq_zero.mp hm.symm
    · intro h1
      rw [h1,geom_eval_one] at hz
      exact (Nat.cast_ne_zero.mpr (by omega : N≠0)) hz
  · rintro ⟨hpow,hne⟩
    rw [hpow,sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hne)

theorem target_derivative (N : ℕ) :
    (Yamamura.truncatedLog N).derivative = geom ℚ N := by
  unfold Yamamura.truncatedLog geom
  rw [derivative_add,derivative_one,zero_add,derivative_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [derivative_C_mul,derivative_X_pow,← mul_assoc,← C_mul,Nat.add_one_sub_one]
  have hn : (((i+1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [one_div,inv_mul_cancel₀ hn,C_1,one_mul]

theorem target_natDegree {N : ℕ} (h : 2≤N) :
    (Yamamura.truncatedLog N).natDegree = N := by
  have he := natDegree_derivative (Yamamura.truncatedLog N)
  rw [target_derivative,geom_natDegree (by omega)] at he
  omega

theorem target_leadingCoeff {N : ℕ} (h : 2≤N) :
    (Yamamura.truncatedLog N).leadingCoeff = (N : ℚ)⁻¹ := by
  have he := leadingCoeff_derivative (Yamamura.truncatedLog N)
  rw [target_natDegree h,target_derivative,(geom_monic (K := ℚ) (by omega)).leadingCoeff] at he
  exact eq_inv_of_mul_eq_one_left he.symm

end Yamamura.Research.P37CriticalGeometry
