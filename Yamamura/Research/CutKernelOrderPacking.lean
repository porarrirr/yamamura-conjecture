module

public import Mathlib

/-! Elementary candidates for the order-packing paper argument.
The finite-group order, CRT and actual harmonic norm bridges are not formalized here.
-/

namespace Yamamura.Research.CutKernelOrderPacking

/-- Monotonicity step once the order and defect divisibilities give inequalities. -/
public theorem budget_mono (u v a b n : ℕ)
    (hu : u ≤ v) (hab : a ≤ b) (hv : (b + 1) * v ≤ n) :
    (a + 1) * u ≤ n := by
  exact le_trans (Nat.mul_le_mul (Nat.add_le_add_right hab 1) hu) hv

/-- A product of large primes has at least the elementary cardinality mass. -/
public theorem mass_bound (B : ℕ) (xs : List ℕ)
    (h : ∀ p ∈ xs, B + 1 ≤ p) :
    (B + 1) ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp : B + 1 ≤ p := h p (by simp)
    have ht : ∀ q ∈ xs, B + 1 ≤ q := by
      intro q hq
      exact h q (by simp [hq])
    simp only [List.length_cons, List.prod_cons, pow_succ]
    calc
      (B + 1) ^ xs.length * (B + 1) ≤ xs.prod * p :=
        Nat.mul_le_mul (ih ht) hp
      _ = p * xs.prod := Nat.mul_comm _ _


/-- Exact strict order-packing control dimensions. -/
public theorem strict_order_packing_dimensions :
    231 ^ 2 = 53361 ∧
    3 * 2 ^ 14 ≤ 53361 ∧ 53361 < 7 * 2 ^ 13 ∧
    53361 < 53377 ∧ 15 * 1155 = 17325 := by
  exact ⟨rfl, by decide, by decide, by decide, rfl⟩

/-- Exact replay dimensions. -/
public theorem replay_dimensions :
    37596 + 2 + 1 = 37599 := by
  rfl

end Yamamura.Research.CutKernelOrderPacking
