module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.InflationReciprocalPairing

/-- The reciprocal pairing at the heart of the all-depth inflation valuation:
pairing `j` with `N - j` in the unit-denominator harmonic sum contributes the
exact numerator `N`, which carries the layer valuation. -/
public theorem inv_add_inv_sub_eq_mul_inv {F : Type*} [Field F] {j N : F}
    (hj : j ≠ 0) (hNj : N - j ≠ 0) :
    j⁻¹ + (N - j)⁻¹ = N * (j * (N - j))⁻¹ := by
  field_simp
  ring

/-- The indices in one pair sum to the layer modulus, so each pair is symmetric
about `N / 2`. -/
public theorem pair_sum_eq (N j : ℤ) : j + (N - j) = N := by
  ring

/-- Pairing is an involution: the partner of the partner is the original index. -/
public theorem pair_involutive (N j : ℤ) : N - (N - j) = j := by
  omega

/-- The stabilized all-depth count: once the depth `r` reaches half the excess
valuation, the minimum is the stable value `(v - e)/2`. -/
public theorem inflation_count_stable {r v e : ℕ} (h : (v - e) / 2 ≤ r) :
    min r ((v - e) / 2) = (v - e) / 2 :=
  Nat.min_eq_right h

/-- Before stabilization the count equals the depth itself. -/
public theorem inflation_count_unstable {r v e : ℕ} (h : r ≤ (v - e) / 2) :
    min r ((v - e) / 2) = r :=
  Nat.min_eq_left h

end Yamamura.Research.InflationReciprocalPairing
