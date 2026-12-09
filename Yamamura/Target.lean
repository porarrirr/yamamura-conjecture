module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! # Yamamura's conjecture -/

namespace Yamamura

open Polynomial

/-- The degree-`n` truncation of `1 - log(1 - X)` over the rationals. -/
public noncomputable def truncatedLog (n : ℕ) : ℚ[X] :=
  1 + ∑ k ∈ Finset.range n, C ((1 : ℚ) / (k + 1 : ℕ)) * X ^ (k + 1)

/-- For each positive degree, the Galois group over ℚ is isomorphic to `Sₙ`. -/
public def conjecture : Prop :=
  ∀ n : ℕ, 0 < n → Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n))

end Yamamura
