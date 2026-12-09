import Mathlib

/-! Algebraic input for the quartic signed-monodromy classification.
The quartic collision conic, even-quartic reflection collapse, and Chebyshev
central-twist identities are the stated first formal obligations. Tame inertia,
Chebotarev density, and the large-sieve insertions remain mathematical obligations. -/

namespace Yamamura.Research.QuarticSignedMonodromy

/-- An even quartic is invariant under reflection: its signed and unsigned
images coincide pointwise paired. This is the even-case collapse of the
signed-image problem. -/
theorem even_quartic_reflection {R : Type*} [CommRing R] (u v x : R) :
    (-x) ^ 4 + u * (-x) ^ 2 + v = x ^ 4 + u * x ^ 2 + v := by ring

/-- Fibers of the even quartic `x⁴+ux²`: equal outputs force either equal
squares (the two-element orbit `x = ±y`) or the collision conic `x²+y²+u=0`. -/
theorem quartic_collision_dichotomy {R : Type*} [CommRing R] [IsDomain R]
    (u x y : R) (h : x ^ 4 + u * x ^ 2 = y ^ 4 + u * y ^ 2) :
    x ^ 2 = y ^ 2 ∨ x ^ 2 + y ^ 2 + u = 0 := by
  have hfact : (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2 + u) = 0 := by
    have he : x ^ 4 + u * x ^ 2 - (y ^ 4 + u * y ^ 2) =
        (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2 + u) := by ring
    have hz : x ^ 4 + u * x ^ 2 - (y ^ 4 + u * y ^ 2) = 0 := sub_eq_zero.mpr h
    rw [he] at hz
    exact hz
  rcases mul_eq_zero.mp hfact with h1 | h2
  · left
    exact sub_eq_zero.mp h1
  · right
    exact h2

/-- The Chebyshev central-twist parametrization: duplication of the trace
variable `z+z⁻¹` squares and subtracts two. This is the fixing-type identity
for the shared-interchange D4 cover. -/
theorem chebyshev_duplication {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    (z + z⁻¹) ^ 2 - 2 = z ^ 2 + (z ^ 2)⁻¹ := by
  field_simp
  ring

/-- The quartic collision conic is symmetric. -/
theorem quartic_conic_symmetric {R : Type*} [CommRing R] (x y u : R) :
    x ^ 2 + y ^ 2 + u = y ^ 2 + x ^ 2 + u := by ring

/-- Square-collapse descent: a power of an even function is even in the same
variable, so the signed image of a power of an even quartic descends to the
quadratic case. -/
theorem even_power_reflection {R : Type*} [CommRing R] (g : R → R) (x : R) (d : ℕ)
    (hg : g (-x) = g x) :
    (g (-x)) ^ d = (g x) ^ d := by rw [hg]

end Yamamura.Research.QuarticSignedMonodromy
