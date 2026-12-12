module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.PrimePairProductInput

/-- Unordered prime pairs inject into their integer products: the fundamental
input for counting order-B subgroup representatives per residue. -/
public theorem prime_mul_prime_eq_iff {p₁ p₂ p₃ p₄ : ℕ}
    (h₁ : p₁.Prime) (_h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime)
    (h : p₁ * p₂ = p₃ * p₄) :
    (p₁ = p₃ ∧ p₂ = p₄) ∨ (p₁ = p₄ ∧ p₂ = p₃) := by
  have hdvd : p₁ ∣ p₃ * p₄ := ⟨p₂, h.symm⟩
  rcases (Nat.Prime.dvd_mul h₁).mp hdvd with h13 | h14
  · have heq : p₁ = p₃ := (Nat.prime_dvd_prime_iff_eq h₁ h₃).mp h13
    rw [heq] at h
    have hrest : p₂ = p₄ := Nat.mul_left_cancel h₃.pos h
    exact Or.inl ⟨heq, hrest⟩
  · have heq : p₁ = p₄ := (Nat.prime_dvd_prime_iff_eq h₁ h₄).mp h14
    rw [heq, mul_comm p₃ p₄] at h
    have hrest : p₂ = p₃ := Nat.mul_left_cancel h₄.pos h
    exact Or.inr ⟨heq, hrest⟩

/-- The triangular pair count with repetition: `t(t+1)/2` unordered products
from `t` primes, written as a binomial coefficient. -/
public theorem pair_count_eq_choose (t : ℕ) :
    t * (t + 1) / 2 = Nat.choose (t + 1) 2 := by
  rw [Nat.choose_two_right]
  have : (t + 1) * (t + 1 - 1) = t * (t + 1) := by
    rw [Nat.add_sub_cancel, Nat.mul_comm]
  rw [this]

/-- The triangular counting function is monotone, the budget-comparison input. -/
public theorem pair_count_monotone {s t : ℕ} (h : s ≤ t) :
    s * (s + 1) / 2 ≤ t * (t + 1) / 2 := by
  rw [pair_count_eq_choose, pair_count_eq_choose]
  exact Nat.choose_le_choose 2 (Nat.succ_le_succ h)

end Yamamura.Research.PrimePairProductInput
