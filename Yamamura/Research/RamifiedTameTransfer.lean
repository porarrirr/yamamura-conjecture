module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.RamifiedTameTransfer

/-- The lowest denominator level surviving modulo the prescribed precision
is still at least the wild exponent, so its monomials fold to constants. -/
theorem denominator_level (h s d v : ℕ) (hs : s ≤ h) (hv : v ≤ h)
    (hd : d ≤ h - s + 1) (hvisible : h - v < d) : s ≤ v := by omega

/-- Losing the wild cyclic hyperbolic summands does not change dimension mod eight,
including after transfer of residue degree f. -/
theorem dropped_dimension (a f : ℕ) (hw : 8 ∣ a - 1) :
    8 ∣ (a - 1) * f := by
  obtain ⟨k, hk⟩ := hw
  exact ⟨k * f, by rw [hk]; ring⟩

/-- A single odd-depth orbit of odd residue degree gives odd valuation. -/
theorem odd_orbit (f d : ℕ) (hf : f % 2 = 1) (hd : d % 2 = 1) :
    (f * d) % 2 = 1 := by rw [Nat.mul_mod, hf, hd]

end Yamamura.Research.RamifiedTameTransfer
