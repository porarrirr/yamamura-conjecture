module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.TraceZeroNorm

/-- The half-Frobenius norm calculation: if the conjugate of `τ` is `-τ`, then
`N(1-τ)=(1-τ)(1+τ)=1-τ²`. -/
public theorem norm_one_sub_of_conjugate_neg {R : Type*} [CommRing R]
    (τ : R) {v : R} (hsq : τ ^ 2 = v) :
    (1 - τ) * (1 + τ) = 1 - v := by
  rw [← hsq]
  ring

/-- The same formula written with the Frobenius conjugate explicitly displayed. -/
public theorem frobenius_norm_one_sub_of_conjugate_neg {R : Type*} [CommRing R]
    (τ : R) {v : R} (p : ℕ) (hconj : τ ^ p = -τ) (hsq : τ ^ 2 = v) :
    (1 - τ) * (1 - τ ^ p) = 1 - v := by
  rw [hconj, sub_neg_eq_add]
  exact norm_one_sub_of_conjugate_neg τ hsq

/-- Inverse half-Frobenius norm formula in a field. -/
public theorem inv_norm_one_sub_of_conjugate_neg {K : Type*} [Field K]
    {τ v : K} (hsq : τ ^ 2 = v) :
    (1 - τ⁻¹) * (1 + τ⁻¹) = 1 - v⁻¹ := by
  have hsqinv : (τ⁻¹) ^ 2 = v⁻¹ := by
    rw [inv_pow, ← hsq]
  rw [← hsqinv]
  ring

end Yamamura.Research.TraceZeroNorm
