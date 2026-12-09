module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.TranspositionPowerSum

/-- Power sums of a transposed pair satisfy the order-two recurrence
with sum `b+c` and product `bc`. -/
theorem pow_sum_recurrence {R : Type*} [CommRing R] (b c : R) {j : ℕ} (hj : 2 ≤ j) :
    b ^ j + c ^ j =
      (b + c) * (b ^ (j - 1) + c ^ (j - 1)) -
        b * c * (b ^ (j - 2) + c ^ (j - 2)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 : r + 2 - 1 = r + 1 := by omega
  have h2 : r + 2 - 2 = r := by omega
  rw [h1, h2]
  ring

/-- Expansion of the two factors coming from a transposed complex-conjugate
pair, in the form used by the fourth-band short-offset recurrence. -/
theorem transposed_pair_expansion {R : Type*} [CommRing R] (b c : R) {k : ℕ} (hk : 4 ≤ k) :
    (1 - b ^ k * c ^ 4) * (1 - c ^ k * b ^ 4) =
      1 - (b * c) ^ 4 * (b ^ (k - 4) + c ^ (k - 4)) + (b * c) ^ (k + 4) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : r + 4 - 4 = r := by omega
  rw [h1]
  ring

end Yamamura.Research.TranspositionPowerSum
