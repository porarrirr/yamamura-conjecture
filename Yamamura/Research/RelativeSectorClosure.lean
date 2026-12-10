import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

namespace Yamamura.Research.RelativeSectorClosure

/-- If every fully split row at level ≤ A is excluded and every shortened
row above an exact depth a ≤ A is excluded, any remaining collision
requires the next power to divide the period. This does not assume
a field or compute any of the individual row gcds. -/
theorem next_power_of_collision {b n A J : ℕ} (hA : 1 ≤ A) (base : b ∣ n)
    (canCollide : ℕ → Prop)
    (full : ∀ j, 2 ≤ j → j ≤ A → ¬ canCollide j)
    (relative : ∀ a j, 1 ≤ a → a ≤ A → b^a ∣ n → ¬ b^(a+1) ∣ n →
      2 ≤ j → a < j → j ≤ J → ¬ canCollide j)
    (collision : ∃ j, 2 ≤ j ∧ j ≤ J ∧ canCollide j) :
    b^(A+1) ∣ n := by
  classical
  by_contra hnext
  let s : Finset ℕ := (Finset.Icc 1 A).filter fun a => b^a ∣ n
  have h1 : 1 ∈ s := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hA⟩, by simpa using base⟩
  let a := s.max' ⟨1, h1⟩
  have hs : a ∈ s := Finset.max'_mem _ _
  obtain ⟨bounds, hdiv⟩ := Finset.mem_filter.mp hs
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp bounds
  have hno : ¬ b^(a+1) ∣ n := by
    intro hd
    by_cases hab : a+1 ≤ A
    · have hh : a+1 ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hab⟩, hd⟩
      have hmax : a+1 ≤ a := Finset.le_max' s _ hh
      omega
    · have he : a+1=A+1 := by omega
      exact hnext (he ▸ hd)
  obtain ⟨j, hj, hjJ, hit⟩ := collision
  by_cases hja : j ≤ a
  · exact full j hj (hja.trans hhi) hit
  · exact relative a j hlo hhi hdiv hno hj (by omega) hjJ hit

/-- Numerical sector implication used after the complete conductor-243
and all lower full and relative unit-gcd certificates have passed. -/
theorem candidate_mod729 {n : ℕ} (base : 3 ∣ n) (canCollide : ℕ → Prop)
    (full : ∀ j, 2 ≤ j → j ≤ 5 → ¬ canCollide j)
    (relative : ∀ a j, 1 ≤ a → a ≤ 5 → 3^a ∣ n → ¬ 3^(a+1) ∣ n →
      2 ≤ j → a < j → j ≤ 12 → ¬ canCollide j)
    (collision : ∃ j, 2 ≤ j ∧ j ≤ 12 ∧ canCollide j) : 729 ∣ n := by
  exact next_power_of_collision (by decide : 1 ≤ 5) base canCollide full relative collision

end Yamamura.Research.RelativeSectorClosure
