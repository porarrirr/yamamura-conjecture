import Mathlib

/-! Algebraic input for the pure-wild parity jump beyond tame cofactor transfer.
The reciprocal shell cancellation and depth arithmetic are the stated next
formal goals. Determining whether the boundary occurs for a square cofactor
remains a mathematical obligation. -/

namespace Yamamura.Research.WildDepthTwo

/-- Reciprocal shell cancellation: inverse differences collapse to a single
quotient — the short reciprocal correction kernel. -/
theorem reciprocal_shell {F : Type*} [Field F] (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    x⁻¹ - y⁻¹ = (y - x) / (x * y) := by
  field_simp

/-- Reciprocal pairing identity: paired inverse shells sum to the modulus
multiple, the extra tame digit cancellation. -/
theorem reciprocal_pairing {F : Type*} [Field F] (j N : F) (hj : j ≠ 0)
    (hNj : N - j ≠ 0) :
    j⁻¹ + (N - j)⁻¹ = N / (j * (N - j)) := by
  field_simp
  ring

/-- Depth strictness: the primitive lift depth `h+2(a−b)+2` strictly
exceeds the tame transfer depth `h+2` whenever `b < a` — the separation
input. -/
theorem depth_strict_separation (h a b : ℕ) (hb : b < a) :
    h + 2 < h + 2 * (a - b) + 2 := by
  omega

/-- Even tower stability: the correction exponent gap `2(a−b)` is strictly
positive and even throughout the even tower. -/
theorem even_tower_gap (a b : ℕ) (hb : b < a) :
    0 < 2 * (a - b) ∧ (2 * (a - b)) % 2 = 0 := by
  omega

/-- Exact control dimensions: `n = 7·11⁴ = 102487` with sole odd
`11`-valuation from conductor `11⁴`. -/
theorem control_dimensions :
    7 * 11 ^ 4 = 102487 ∧ 11 ^ 4 = 14641 ∧ 102487 = 7 * 14641 := by
  exact ⟨rfl, rfl, rfl⟩

end Yamamura.Research.WildDepthTwo
