import Mathlib

/-!
# Stationary Taylor precision: arithmetic sublemma
Candidate only. Lean was unavailable when this module was written.
The eventual consumer is the Taylor coefficient bound for
A' = p^e G at a root of G.
-/

namespace Yamamura.Research

private theorem three_pow_lower (v : ℕ) : v + 3 ≤ 3 ^ (v + 1) := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    calc
      v.succ + 3 ≤ (v + 3) * 3 := by omega
      _ ≤ 3 ^ (v + 1) * 3 := Nat.mul_le_mul_right 3 ih
      _ = 3 ^ (v.succ + 1) := (pow_succ (3 : ℕ) (v + 1)).symm

/-- If p^v ≤ i, p ≥ 3 and i ≥ 2, then the i-th Taylor term
with a denominator of valuation v and an increment of valuation k ≥ 1
has excess exponent at least 2k. -/
theorem stationary_exponent_bound
    (p i k v : ℕ) (hp : 3 ≤ p) (hi : 2 ≤ i) (hk : 1 ≤ k)
    (hv : p ^ v ≤ i) : 2 * k + v ≤ i * k := by
  have hvi : v + 2 ≤ i := by
    cases v with
    | zero => omega
    | succ w =>
      have h3 : 3 ^ (w + 1) ≤ p ^ (w + 1) := by
        gcongr
      have h := three_pow_lower w
      omega
  have hmul : (v + 2) * k ≤ i * k := Nat.mul_le_mul_right k hvi
  have hvk : v ≤ v * k := by
    simpa using Nat.mul_le_mul_left v hk
  rw [Nat.add_mul] at hmul
  omega

end Yamamura.Research
