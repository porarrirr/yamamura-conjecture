import Mathlib

/-! Algebraic input for the quadratic-deflation squareclass formula.
The exact quadratic completion, its second-order Taylor exactness, and the
Morse local model sign are the kernel-checkable core. The full discriminant
factorization `S²B`, distinct-degree factor parity, and uniform rescue of
paired columns remain mathematical obligations. -/

namespace Yamamura.Research.MorseSquareclassDeflation

/-- Integral quadratic completion: `4a·(ax²+bx+c) = (2ax+b)² + (4ac−b²)`.
This is the division-free canonical coordinate change at the heart of the
quadratic deflation. -/
theorem quadratic_completion {R : Type*} [CommRing R] (a b c x : R) :
    4 * a * (a * x ^ 2 + b * x + c) =
      (2 * a * x + b) ^ 2 + (4 * a * c - b ^ 2) := by
  ring

/-- Exact second-order remainder for a quadratic: after shifting to the
critical point, the value defect is exactly the leading coefficient times
the squared displacement — no higher-order error exists. -/
theorem quadratic_exact_remainder {R : Type*} [CommRing R] (a x₀ h : R) :
    a * (x₀ + h) ^ 2 = a * x₀ ^ 2 + 2 * a * x₀ * h + a * h ^ 2 := by
  ring

/-- At a critical point (`2ax₀+b = 0` scaled), the shifted value collapses
to the discriminant term: the Morse local model `−2A(ξ)/A″(ξ)` input. -/
theorem critical_value_collapse {R : Type*} [CommRing R] (a b c x₀ : R)
    (hcrit : 2 * a * x₀ + b = 0) :
    4 * a * (a * x₀ ^ 2 + b * x₀ + c) = 4 * a * c - b ^ 2 := by
  have h := quadratic_completion a b c x₀
  rw [hcrit, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h
  exact h

/-- The even-degree factor parity sign: an even number of negative factors
contributes a positive sign — the `(-1)` per even-degree factor input. -/
theorem even_factor_sign {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ (2 * k) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

/-- Exact control dimensions of the deflation replay. -/
theorem replay_dimensions :
    308 = 7 + 301 := by
  rfl

end Yamamura.Research.MorseSquareclassDeflation
