module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.BooleanMoebiusInput

/-- The Boolean Möbius collapse: for `n ≥ 1` the alternating binomial sum
vanishes, `∑ C(n,k)(-1)^k = (1-1)^n = 0`. This is the kernel of Boolean
Möbius inversion over exact-support blocks. -/
public theorem alternating_binomial_sum_eq_zero {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ)) ^ k * (Nat.choose n k : ℤ) = 0 := by
  have hbinom : ((-1 : ℤ) + 1) ^ n =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * 1 ^ (n - k) * (Nat.choose n k : ℤ) :=
    add_pow (-1 : ℤ) 1 n
  have hzero : ((-1 : ℤ) + 1) ^ n = 0 := by
    have : (-1 : ℤ) + 1 = 0 := by ring
    rw [this]
    exact zero_pow hn.ne'
  rw [hzero] at hbinom
  have hsum : (∑ k ∈ Finset.range (n + 1), ((-1 : ℤ)) ^ k * (Nat.choose n k : ℤ)) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * 1 ^ (n - k) * (Nat.choose n k : ℤ) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one]
  rw [hsum]
  exact hbinom.symm

/-- The nondegenerate case: for `n = 0` the alternating sum is `1`. -/
public theorem alternating_binomial_sum_zero :
    ∑ k ∈ Finset.range (0 + 1), ((-1 : ℤ)) ^ k * (Nat.choose 0 k : ℤ) = 1 := by
  decide

/-- Symmetric difference by a fixed element pair-signs: adding one element
flips the cardinality parity weight. -/
public theorem sign_erase_insert {α : Type*} [DecidableEq α] {s : Finset α} {a : α} :
    ((-1 : ℤ)) ^ (insert a s).card = -((-1 : ℤ) ^ s.card) ∨ insert a s = s := by
  by_cases ha : a ∈ s
  · right
    exact Finset.insert_eq_of_mem ha
  · left
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    ring

end Yamamura.Research.BooleanMoebiusInput
