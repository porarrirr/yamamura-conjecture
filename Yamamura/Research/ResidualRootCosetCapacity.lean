import Mathlib

namespace Yamamura.Research.ResidualRootCosetCapacity

/-- Elementary capacity bound when precisely one degree remains. -/
theorem capacity (M J t b : ℕ) (hJ : 1 ≤ J)
    (hM : M = (J + 1) * t + 1) (hb : (J + 1) * b ≤ M) :
    b ≤ t := by
  by_contra! h
  have htb : t + 1 ≤ b := by omega
  have hx := Nat.mul_le_mul_left (J + 1) htb
  rw [Nat.mul_succ] at hx
  omega

/-- If equality is excluded, the joint capacity drops by one fibre. -/
theorem capacity_strict (M J t b : ℕ) (hJ : 1 ≤ J)
    (hM : M = (J + 1) * t + 1) (hb : (J + 1) * b ≤ M)
    (hne : b ≠ t) : b ≤ t - 1 := by
  have h := capacity M J t b hJ hM hb
  omega

/-- Constant-term product identity for the residual linear factor.
The full polynomial and cyclotomic-fibre bridges are not formalized here. -/
theorem residual_root_power {K : Type*} [Field K]
    (a c b : K) (M k : ℕ) (hc : c ≠ 0)
    (hconst : c * (-a) * b ^ k = 1)
    (hb : (b ^ k) ^ M = 1) :
    a ^ M = (-c⁻¹) ^ M := by
  have hh : c ^ M * (-a) ^ M = 1 := by
    have h := congrArg (fun x : K => x ^ M) hconst
    simpa only [mul_pow, hb, mul_one, one_pow] using h
  have hcm : c ^ M ≠ 0 := pow_ne_zero M hc
  have ha : (-a) ^ M = (c ^ M)⁻¹ := by
    calc
      (-a) ^ M = (c ^ M)⁻¹ * (c ^ M * (-a) ^ M) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcm, one_mul]
      _ = (c ^ M)⁻¹ := by rw [hh, mul_one]
  calc
    a ^ M = (-1 * (-a)) ^ M := by rw [neg_one_mul, neg_neg]
    _ = (-1) ^ M * (-a) ^ M := mul_pow _ _ _
    _ = (-1) ^ M * (c⁻¹) ^ M := by rw [ha, inv_pow]
    _ = (-c⁻¹) ^ M := by rw [← mul_pow, neg_one_mul]


/-- Exact hard-degree scale and refined strict capacity dimensions. -/
theorem strict_hard49_dimensions :
    7 ^ 2 = 49 ∧
    3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 ∧
    21 < 24 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    210 + 95 + 3 = 308 := by
  rfl

end Yamamura.Research.ResidualRootCosetCapacity
