module

public import Mathlib

@[expose] public section

/-! Kernel-checked polynomial root bound used as the first interpolation
ingredient.  The finite-field tower degree and norm reduction are not
formalized here. -/

namespace Yamamura.Research.PrimitiveInterpolationRootBound

open Polynomial

theorem finite_root_card_le_natDegree {F : Type*} [Field F]
    (P : F[X]) (Z : Finset F) (hP : P ≠ 0)
    (hroot : ∀ z ∈ Z, P.IsRoot z) :
    Z.card ≤ P.natDegree := by
  classical
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  rw [Polynomial.mem_roots hP]
  exact hroot z hz

end Yamamura.Research.PrimitiveInterpolationRootBound
