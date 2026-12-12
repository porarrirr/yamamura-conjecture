module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.RamifiedIdentitySign

/-- In dimension divisible by eight the number of unordered diagonal pairs is even.
This kills the scalar self-pair factor in the Hasse scaling formula. -/
theorem even_pair_count (k : ℕ) : Even ((8 * k * (8 * k - 1)) / 2) := by
  have h : 8 * k * (8 * k - 1) = 2 * (4 * k * (8 * k - 1)) := by ring
  rw [h]
  have hd : 2 * (4 * k * (8 * k - 1)) / 2 = 4 * k * (8 * k - 1) := by omega
  rw [hd]
  exact ⟨2 * k * (8 * k - 1), by ring⟩

/-- An odd square has wild nonidentity dimension divisible by eight. -/
theorem odd_square_dimension (j : ℕ) : 8 ∣ (2 * j + 1)^2 - 1 := by
  have h : (2 * j + 1)^2 = 4 * (j * (j + 1)) + 1 := by ring
  rw [h, Nat.add_sub_cancel]
  have hj : j % 2 = 0 ∨ (j + 1) % 2 = 0 := by omega
  rcases hj with he | he
  · have hy : j = 2 * (j / 2) := by omega
    have hp : j * (j + 1) = 2 * ((j / 2) * (j + 1)) := by
      calc
        j * (j + 1) = (2 * (j / 2)) * (j + 1) := congrArg (· * (j + 1)) hy
        _ = _ := by ring
    exact ⟨(j / 2) * (j + 1), by rw [hp]; ring⟩
  · have hy : j + 1 = 2 * ((j + 1) / 2) := by omega
    exact ⟨j * ((j+1)/2), by rw [show j * (j+1) = j * (2 * ((j+1)/2)) from congrArg (j * ·) hy]; ring⟩

end Yamamura.Research.RamifiedIdentitySign
