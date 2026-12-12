import Mathlib

/-! Elementary candidate for parity-reduced real relative ideal matching.
The actual cyclotomic ideal and absolute norm bridge is not formalized here. -/

open scoped BigOperators

namespace Yamamura.Research.PrimeSquareParityMatching

theorem parityOverlap_le_min (a b : ℕ) :
    (a % 2) * (b % 2) ≤ min a b := by
  by_cases ha : a % 2 = 0
  · simp [ha]
  by_cases hb : b % 2 = 0
  · simp [hb]
  have h1 : a % 2 = 1 := by omega
  have h2 : b % 2 = 1 := by omega
  rw [h1, h2, one_mul]
  exact le_min (by omega) (by omega)

theorem matchingCount {G : Type*} [Group G] [Fintype G]
    (a b : G → ℕ) :
    (∑ s : G, ∑ x : G, a (s⁻¹ * x) * b x) =
      (∑ x : G, a x) * (∑ x : G, b x) := by
  classical
  have h (x : G) : (∑ s : G, a (s⁻¹ * x)) = ∑ s : G, a s := by
    let e : G ≃ G :=
      { toFun := fun s => s⁻¹ * x
        invFun := fun t => x * t⁻¹
        left_inv := by intro s; simp
        right_inv := by intro t; simp }
    exact Fintype.sum_equiv e _ _ (by intro s; rfl)
  calc
    (∑ s : G, ∑ x : G, a (s⁻¹ * x) * b x) =
        ∑ x : G, ∑ s : G, a (s⁻¹ * x) * b x := Finset.sum_comm
    _ = ∑ x : G, (∑ s : G, a (s⁻¹ * x)) * b x := by
      simp only [Finset.sum_mul]
    _ = ∑ x : G, (∑ s : G, a s) * b x := by simp only [h]
    _ = (∑ x : G, a x) * (∑ x : G, b x) := by rw [Finset.mul_sum]

theorem weightedParity (f r s : ℕ) :
    (f * f * r * s) % 2 = ((f * r) % 2 * ((f * s) % 2)) % 2 := by
  rw [← Nat.mul_mod]
  congr 1
  ac_rfl


/-- Exact hard prime-square dimensions of the actual rows. -/
theorem actual_hard_dimensions :
    5 ^ 2 = 25 ∧
    3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 ∧
    7 ^ 2 = 49 ∧
    3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    69904 + 135 + 57 + 2 + 6 = 70104 := by
  rfl

end Yamamura.Research.PrimeSquareParityMatching
