module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace Yamamura.Research.MixedDyadicFrequency

/-- The capacity comparison for a term with k excess valuation units. -/
theorem slack_bound (k : ℕ) : k + 2 ≤ 2 * 2^k := by
  induction k with
  | zero => decide
  | succ k hk =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega

/-- Two or more excess units already leave less than half the full window. -/
theorem two_slack_bound (k : ℕ) : (k+2) + 2 ≤ 2^(k+2) := by
  induction k with
  | zero => decide
  | succ k hk =>
    rw [show k.succ + 2 = (k + 2) + 1 by omega, Nat.pow_succ]
    omega

/-- Integer absolute frequencies use twice their normalized radius.
If a frequency survives the cofactor orbit product it is a multiple of m. -/
theorem cutoff (s k w m : ℕ) (hw : 0 < w) (hm : 2^(s+k) ≤ m)
    (hr : 2*w + 2 ≤ (k+2) * 2^s) (hd : m ∣ w) : False := by
  have h := Nat.mul_le_mul_right (2^s) (slack_bound k)
  have h' : (k+2)*2^s ≤ 2 * 2^(s+k) := by
    calc
      _ ≤ (2*2^k)*2^s := h
      _ = 2 * 2^(s+k) := by rw [Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (2^k) (2^s)]
  have hd' := Nat.le_of_dvd hw hd
  omega

/-- At the first possible level, a largest shell two or more below the top
cannot survive regardless of the strict-Q3 offset. -/
theorem first_two_shells (s k w m : ℕ) (hw : 0 < w)
    (hm : 2^(s+k+1) < m)
    (hr : 2*w+2 ≤ ((k+2)+2)*2^s) (hd : m ∣ w) : False := by
  have h := Nat.mul_le_mul_right (2^s) (two_slack_bound k)
  have h' : ((k+2)+2)*2^s ≤ 2 * 2^(s+k+1) := by
    have e : s + (k + 2) = s + k + 1 + 1 := by omega
    calc
      _ ≤ 2^(k+2)*2^s := h
      _ = 2^(s + (k+2)) := by
        rw [Nat.mul_comm (2^(k+2)) (2^s)]
        exact (Nat.pow_add 2 s (k+2)).symm
      _ = 2 * 2^(s+k+1) := by rw [e, Nat.pow_succ, Nat.mul_comm]
  have hd' := Nat.le_of_dvd hw hd
  omega

/-- Positive top, negative next, positive next are the optional frequencies
in the first possible digit. Negative top is always present. -/
def firstBit (n M m R : ℕ) : ℕ :=
  (1 + (if m*M ≤ R*(n-M) then 1 else 0) +
       (if 4*m < 3*R then 1 else 0) +
       (if 2*m*M ≤ R*(n-M/2) then 1 else 0)) % 2

theorem controls :
    firstBit 441 256 49 64 = 1 ∧
    firstBit 441 256 9 16 = 0 ∧
    firstBit 3249 2048 9 16 = 1 ∧
    firstBit 3249 2048 361 512 = 0 ∧
    firstBit 25921 16384 529 1024 = 0 := by
  decide +kernel

end Yamamura.Research.MixedDyadicFrequency
