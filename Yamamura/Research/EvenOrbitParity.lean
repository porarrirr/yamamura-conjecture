module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.EvenOrbitParity

/-- An orbit of even residue degree contributes even valuation; an odd-degree
orbit contributes the parity of the valuation at one root. -/
public theorem weighted_orbit_valuation_parity (d v : ℕ) :
    (d * v) % 2 = if d % 2 = 0 then 0 else v % 2 := by
  rw [Nat.mul_mod]
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hd with hd | hd <;> simp [hd]

end Yamamura.Research.EvenOrbitParity
