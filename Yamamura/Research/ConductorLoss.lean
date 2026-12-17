module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A missing prime power saves one doubling in the order estimate -/

public section
namespace Yamamura.Research.ConductorLoss

/-- Bound a sequence up to a specified index. No sign assumption on its entries. -/
theorem doubling (u : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, u (i+1) ≤ 2 * u i) :
    u n ≤ 2^n * u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := ih (fun i hi => h i (by omega))
    rw [pow_succ]
    linarith [h n (by omega)]

/-- The log bound if a step after the initial coordinate can be skipped. -/
theorem skip (u : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (h : ∀ i < n, u (i+1) ≤ 2 * u i)
    (h₀ : u 0 ≤ 2 * t) (hs : ∃ i < n, u (i+1) ≤ u i) :
    u n ≤ 2^n * t := by
  induction n with
  | zero => obtain ⟨i,hi,_⟩ := hs; omega
  | succ n ih =>
    obtain ⟨i,hi,he⟩ := hs
    have h' : ∀ j < n, u (j+1) ≤ 2 * u j := fun j hj => h j (by omega)
    rw [pow_succ]
    by_cases e : i = n
    · subst i
      have hle := mul_le_mul_of_nonneg_left h₀ (show (0:ℝ) ≤ 2^n from
        pow_nonneg (by norm_num) _)
      linarith [doubling u n h']
    · linarith [ih h' ⟨i, by omega, he⟩, h n (by omega)]

/-- Write M, D and T for the logarithms of the root, cofactor and order
parameter. Index zero of u is the first prime. The last premise records
the alternative between all loss at that prime and a later skipped step. -/
theorem cofactor (u : ℕ → ℝ) (n : ℕ) (M D T : ℝ)
    (h : ∀ i < n, u (i+1) ≤ 2 * u i)
    (h₀ : u 0 ≤ 2 * T) (hend : u n = T + M - D)
    (hrange : 2^n * D ≤ M)
    (hloss : u 0 ≤ 2*T - D ∨ ∃ i < n, u (i+1) ≤ u i) :
    M + (2^n - 1)*D ≤ (2*2^n - 1)*T := by
  have hp : (0:ℝ) ≤ 2^n := pow_nonneg (by norm_num) _
  rcases hloss with hfirst | hlater
  · linarith [doubling u n h, mul_le_mul_of_nonneg_left hfirst hp]
  have hb := skip u n T h h₀ hlater
  have hd : D ≤ T := by
    by_contra! hdt
    obtain ⟨i,hi,_⟩ := hlater
    have hk : (1:ℝ) < 2^n := one_lt_pow₀ (by norm_num) (by omega)
    linarith [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hdt)]
  linarith [mul_le_mul_of_nonneg_left hd hp]

end Yamamura.Research.ConductorLoss
