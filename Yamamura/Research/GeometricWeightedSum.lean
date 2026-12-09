module
public import Mathlib
@[expose] public section
namespace Yamamura.Research.GeometricWeightedSum
open Polynomial Finset
noncomputable def geomPolyW {K : Type*} [CommRing K] (m : ℕ) : K[X] :=
  ∑ i ∈ Finset.range m, X ^ i

theorem geomPolyW_mul (K : Type*) [CommRing K] (m : ℕ) :
    geomPolyW (K:=K) m * (X - 1) = X ^ m - 1 := by
  exact geom_sum_mul X m

theorem geomPolyW_deriv_mul (K : Type*) [Field K] (m : ℕ) :
    (geomPolyW (K:=K) m).derivative * (X - 1) + geomPolyW (K:=K) m =
      C (m : K) * X ^ (m - 1) := by
  have h := congrArg Polynomial.derivative (geomPolyW_mul K m)
  simpa [derivative_mul, derivative_sub, derivative_X_pow] using h

theorem geomPolyW_derivative_eval {K : Type*} [Field K] (t : K) (m : ℕ) :
    ((geomPolyW (K:=K) m).derivative).eval t =
      ∑ i ∈ Finset.range m, (i : K) * t ^ (i - 1) := by
  rw [geomPolyW, derivative_sum, eval_finsetSum]
  simp [derivative_X_pow]

theorem t_mul_geomPolyW_derivative_eval {K : Type*} [Field K] (t : K) (m : ℕ) :
    t * ((geomPolyW (K:=K) m).derivative).eval t =
      ∑ i ∈ Finset.range m, (i : K) * t ^ i := by
  rw [geomPolyW_derivative_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  cases i with
  | zero => simp
  | succ i =>
      have h : i + 1 - 1 = i := by omega
      rw [h]
      ring

theorem geomPolyW_eval {K : Type*} [Field K] (t : K) (m : ℕ) :
    (geomPolyW (K:=K) m).eval t = ∑ i ∈ Finset.range m, t ^ i := by
  simp [geomPolyW]

public theorem weighted_geom_sum_mul_one_sub {K : Type*} [Field K] (t : K) {m : ℕ}
    (hm : 0 < m) (ht : t ≠ 1) (htm : t ^ m = 1) :
    (1 - t) * ∑ i ∈ Finset.range m, (i : K) * t ^ i = -(m : K) := by
  have hsumzero : ∑ i ∈ Finset.range m, t ^ i = 0 := by
    have hmul := geom_sum_mul t m
    rw [htm, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ht)
  have hgeomzero : (geomPolyW (K:=K) m).eval t = 0 := by
    rw [geomPolyW_eval]
    exact hsumzero
  have hval := congrArg (fun Q : K[X] => Q.eval t) (geomPolyW_deriv_mul K m)
  simp [eval_add, eval_mul, hgeomzero] at hval
  have htD := t_mul_geomPolyW_derivative_eval t m
  have htw : t * (((geomPolyW (K:=K) m).derivative).eval t * (t - 1)) =
      (m : K) * t ^ m := by
    calc
      t * (((geomPolyW (K:=K) m).derivative).eval t * (t - 1)) =
          t * ((m : K) * t ^ (m - 1)) := by rw [hval]
      _ = (m : K) * (t * t ^ (m - 1)) := by ring
      _ = (m : K) * t ^ m := by
            have hpow : t * t ^ (m - 1) = t ^ m := by
              rw [← pow_succ']
              have hm1 : m - 1 + 1 = m := by omega
              rw [hm1]
            rw [hpow]
  rw [← mul_assoc] at htw
  have hleft : t * ((geomPolyW (K:=K) m).derivative).eval t * (t - 1) =
      (∑ i ∈ Finset.range m, (i : K) * t ^ i) * (t - 1) := by rw [htD]
  rw [hleft, htm] at htw
  have hmain : (∑ i ∈ Finset.range m, (i : K) * t ^ i) * (t - 1) = (m : K) := by simpa using htw
  have hcomm := hmain
  rw [mul_comm] at hcomm
  -- (t-1)W=m, hence (1-t)W=-m
  calc
    (1 - t) * ∑ i ∈ Finset.range m, (i : K) * t ^ i
        = -((t - 1) * ∑ i ∈ Finset.range m, (i : K) * t ^ i) := by ring
    _ = -(m : K) := by rw [hcomm]

end Yamamura.Research.GeometricWeightedSum
