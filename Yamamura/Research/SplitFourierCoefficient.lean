module

public import Yamamura.Research.FrobeniusRowCrossCut

public section

namespace Yamamura.Research.SplitFourierCoefficient

open FrobeniusRowCrossCut

/-- The natural-exponent inverse character is `w^(n-j)`.
Avoid division so the identity also gives the scaled output directly. -/
theorem scaled_inverse {K : Type*} [Field K] (w : K) (n j : ℕ)
    (hw : orderOf w = n) (hj : j < n) (c : ℕ → K) :
    (∑ i ∈ Finset.range n, (∑ k ∈ Finset.range n, c k * (w ^ k) ^ i) *
      (w ^ (n - j)) ^ i) = (n : K) * c j := by
  simp_rw [Finset.sum_mul, mul_assoc, ← mul_pow, ← pow_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fibre_power_sum w n _ hw]
  rw [Finset.sum_eq_single j]
  · have he : j + (n - j) = n := by omega
    simp [he, mul_comm]
  · intro k hk hkj
    have hk' : k < n := Finset.mem_range.mp hk
    have hh : ¬ n ∣ k + (n - j) := by
      rintro ⟨l, hl⟩
      have hp : 0 < k + (n - j) := by omega
      have hlt : k + (n - j) < n + n := by omega
      have hl0 : l ≠ 0 := by rintro rfl; simp at hl; omega
      have hl2 : l < 2 := by
        by_contra! h2
        have hm := Nat.mul_le_mul_left n h2
        omega
      have hl1 : l = 1 := by omega
      subst l
      simp at hl
      omega
    simp [hh]
  · simp [hj]

end Yamamura.Research.SplitFourierCoefficient
