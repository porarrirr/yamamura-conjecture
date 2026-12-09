module

public import Mathlib

@[expose] public section

/-! Kernel-checked arithmetic endpoint of the cubic singular band argument. The valuation identity is an explicit hypothesis,
not an axiom or a claim to have formalized the local field proof. -/

namespace Yamamura.Research.ThirteenAdicCubicBands

theorem odd_valuation_of_formula (n e v : ℤ) (k : ℤ)
    (hn : n = 2 * k + 1) (hv : v = 3 - e * (n - 1)) :
    ∃ j : ℤ, v = 2 * j + 1 := by
  refine ⟨1 - e * k, ?_⟩
  rw [hv, hn]
  ring

end Yamamura.Research.ThirteenAdicCubicBands
