module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Two ramified calculations for the signed-distance argument

Only the coefficient computations are formalized. The cyclotomic norm
identification, rational-prime support and height estimates are separate.
-/

public section
namespace Yamamura.Research.QAdicSignedDistance

open Polynomial

/-- The polynomial whose special value occurs in the upper norm at depth two. -/
noncomputable def harmonic (q : ℕ) : (ZMod q)[X] :=
  ∑ j ∈ Finset.range (q - 1), C (((j + 1 : ℕ) : ZMod q)⁻¹) * X ^ (j + 1)

/-- The derivative at one detects the residue in the nonreduced ring:
one must not replace the whole quotient by evaluation at one. -/
theorem harmonic_derivative {q : ℕ} [hq : Fact q.Prime] :
    eval 1 (derivative (harmonic q)) = ((q - 1 : ℕ) : ZMod q) := by
  unfold harmonic
  rw [derivative_sum, eval_finsetSum]
  calc
    _ = ∑ _j ∈ Finset.range (q - 1), (1 : ZMod q) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have h : ((j + 1 : ℕ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [derivative_C_mul_X_pow, inv_mul_cancel₀ h]
      simp
    _ = _ := by simp

/-- The leading coefficient operator induced by the multiplicative filters. -/
noncomputable def filtered {q : ℕ} : List ℕ → (ZMod q)[X] → (ZMod q)[X]
  | [], f => f
  | u :: us, f => filtered us (f - f.comp (X ^ u))

private theorem filtered_derivative_ne_zero {q : ℕ} [hq : Fact q.Prime]
    (us : List ℕ) (hu : ∀ u ∈ us, (u : ZMod q) ≠ 1)
    (f : (ZMod q)[X]) (hf : eval 1 (derivative f) ≠ 0) :
    eval 1 (derivative (filtered us f)) ≠ 0 := by
  induction us generalizing f with
  | nil => exact hf
  | cons u us ih =>
    rw [filtered]
    apply ih (fun t ht => hu t (List.mem_cons_of_mem _ ht))
    have h := hu u (by simp)
    rw [map_sub, eval_sub, derivative_comp, eval_mul, eval_comp, eval_pow, eval_X,
      one_pow, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    convert mul_ne_zero hf (sub_ne_zero.mpr (Ne.symm h)) using 1
    ring

/-- Nonzero in (ℤ/q)[X]/Φ_q despite ramification, also after arbitrary filters. -/
theorem harmonic_nonzero_mod_cyclotomic {q : ℕ} [hq : Fact q.Prime] (h3 : 3 ≤ q)
    (us : List ℕ) (hu : ∀ u ∈ us, (u : ZMod q) ≠ 1) :
    ¬ cyclotomic q (ZMod q) ∣ filtered us (harmonic q) := by
  have hp : ¬ q ∣ 1 := by simp [show q ≠ 1 by omega]
  have he := cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod q) hp
  rw [one_mul, cyclotomic_one] at he
  have hz : eval 1 (derivative (harmonic q)) ≠ 0 := by
    rw [harmonic_derivative, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [he]
  intro h
  obtain ⟨f, hf⟩ := pow_sub_one_dvd_derivative_of_pow_dvd h
  apply filtered_derivative_ne_zero us hu _ hz
  rw [hf, eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self,
    zero_pow (by omega : q - 1 - 1 ≠ 0), zero_mul]

section Ring

variable {R : Type*} [CommRing R]

private theorem nilpotent_binomial (h : R) (hh : h ^ 3 = 0) (k : ℕ) :
    (1 + h) ^ k = 1 + (k : R) * h + (k.choose 2 : R) * h ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add k (k.choose 2),
      Nat.cast_succ]
    linear_combination (k.choose 2 : R) * hh

private theorem mixed_terms {ι : Type*} (s : Finset ι) (w : ι → R)
    (u v : R) (hu : v * u = v) (hv : v ^ 2 = 0) :
    ∏ i ∈ s, (u + v * w i) = u ^ s.card + v * ∑ i ∈ s, w i := by
  classical
  have hpow (k : ℕ) : v * u ^ k = v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, hu]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Finset.card_insert_of_notMem hi, pow_succ,
      Finset.sum_insert hi]
    linear_combination (∑ j ∈ s, w j) * hu + w i * hpow s.card +
      w i * (∑ j ∈ s, w j) * hv

/-- The product of q conjugates after passing to an integer ring modulo q³.
The trace-zero condition removes the only linear term involving the wᵢ. -/
theorem relative_norm_mod_cube {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hc : (q : R) ^ 3 = 0) (t : R) (w : Fin q → R) (htr : ∑ i, w i = 0) :
    ∏ i, (1 + (q : R) * t + (q : R) ^ 2 + (q : R) ^ 2 * w i) =
      1 + (q : R) ^ 2 * t := by
  let h : R := (q : R) * t + (q : R) ^ 2
  have hu : (q : R) ^ 2 * (1 + h) = (q : R) ^ 2 := by
    dsimp [h]
    linear_combination (t + (q : R)) * hc
  have hv : ((q : R) ^ 2) ^ 2 = 0 := by linear_combination (q : R) * hc
  have hn : h ^ 3 = 0 := by
    dsimp [h]
    linear_combination (t + (q : R)) ^ 3 * hc
  obtain ⟨k, hk⟩ := hq.dvd_choose_self (by decide : 2 ≠ 0) h3
  simp_rw [add_assoc 1 ((q : R) * t) ((q : R) ^ 2)]
  change ∏ i, (1 + h + (q : R) ^ 2 * w i) = _
  rw [mixed_terms Finset.univ w (1 + h) ((q : R) ^ 2) hu hv, htr,
    mul_zero, add_zero, Finset.card_univ, Fintype.card_fin, nilpotent_binomial h hn,
    hk, Nat.cast_mul]
  dsimp [h]
  linear_combination (1 + (k : R) * (t + (q : R)) ^ 2) * hc

/-- A single multiplicative difference subtracts the order-q² coefficients.
This form makes no cancellation of a nonunit in the quotient ring. -/
theorem filter_step (z a b : R) (h : z ^ 3 = 0) :
    (1 + z ^ 2 * (a - b)) * (1 + z ^ 2 * b) = 1 + z ^ 2 * a := by
  linear_combination z * b * (a - b) * h

end Ring

end Yamamura.Research.QAdicSignedDistance
