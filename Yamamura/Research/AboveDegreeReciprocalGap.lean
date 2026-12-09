module

public import Mathlib

@[expose] public section

/-! Candidate elementary endpoint for the above-degree reciprocal identity.
Kernel-checked elementary endpoint. The finite logarithm identity and
general odd-torsion statement remain separate mathematical obligations. -/
namespace Yamamura.Research.AboveDegreeReciprocalGap

public theorem gap_two_identity {K : Type*} [Field K] (z : K) :
    1 + z ^ 2 + (z + z) = (1 + z) ^ 2 := by
  ring

public theorem gap_two_no_reciprocal_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (n : ℕ) (k : ℕ) (hn : n = 2 * k + 1)
    (z : K) (hz : z ^ n = 1)
    (hrecip : 1 + z ^ 2 + (z + z) = 0) : False := by
  have hs : (1 + z) ^ 2 = 0 := (gap_two_identity z).symm.trans hrecip
  have hz0 : 1 + z = 0 := by
    rw [pow_two] at hs
    exact (mul_eq_zero.mp hs).elim id id
  have hm : z = -1 := by linear_combination hz0
  rw [hm, hn, pow_succ, pow_mul] at hz
  norm_num at hz
  apply h2
  linear_combination -hz

end Yamamura.Research.AboveDegreeReciprocalGap
