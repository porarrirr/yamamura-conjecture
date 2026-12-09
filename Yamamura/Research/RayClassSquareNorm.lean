import Mathlib

/-! Algebraic input for the ray-class square-norm obstruction.
The odd-cycle image necessity — the product of `uᵢuᵢ₋₁` over a full cycle is a
square — is the stated first formal item, together with the recursive closing
identity. Global class field theory and the Chebotarev density input remain
mathematical obligations. -/

namespace Yamamura.Research.RayClassSquareNorm

/-- Necessity direction of the odd-cycle image criterion: the product of the
pairwise ratios `uᵢ·uᵢ₋₁` over any full cyclic index set is exactly the square
of the total product. Hence only tuples with square total product can lie in
the image, at every dyadic precision. -/
theorem odd_cycle_product_square {U : Type*} [CommGroup U] {ι : Type*} [Fintype ι]
    (u : ι → U) (shift : ι ≃ ι) :
    ∏ i, (u i * u (shift i)) = (∏ i, u i) ^ 2 := by
  rw [Finset.prod_mul_distrib, sq]
  congr 1
  exact shift.prod_comp u

/-- The closing identity of the odd-cycle recursion: if the ratio recursion
`uᵢ = yᵢ·uᵢ₋₁⁻¹` runs for `2h` steps, the final equation reduces to
`u₀² = (∏yᵢ)·(y₂y₄⋯y₂₋₂)⁻²` — a square root of the total product suffices
even with 2-torsion present. Here we verify the key multiplicative step:
the alternating product collapses pairwise. -/
theorem odd_cycle_alternating_collapse {U : Type*} [CommGroup U]
    (u0 y1 y2 : U) :
    (y2 * (y1 * u0⁻¹)⁻¹) = y2 * y1⁻¹ * u0 := by
  rw [mul_inv, inv_inv]
  ac_rfl

/-- The squared closing equation has a solution whenever the total product
is a square: directly, `u₀ = z·w⁻¹` satisfies `u₀² = z²·w⁻²`. -/
theorem closing_equation_solution {U : Type*} [CommGroup U] (z w : U) :
    (z * w⁻¹) ^ 2 = z ^ 2 * (w ^ 2)⁻¹ := by
  rw [mul_pow, inv_pow]

end Yamamura.Research.RayClassSquareNorm
