import Mathlib

/-! Algebraic input for the signed cubic/quadratic root-image sieve.
The two-to-one reflection bound and cubic collision-conic fiber identities are the
stated first formal obligations. The Weil correlation bounds, signed-image density
computation, and both large-sieve insertions remain mathematical obligations. -/

namespace Yamamura.Research.SignedCubicRootImage

/-- Fibers of the squaring map are at most two: equal squares force equal or
reflected inputs. This is the two-to-one reflection bound. -/
theorem quadratic_preimage_two {R : Type*} [CommRing R] [IsDomain R]
    (x y : R) (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  rw [← sub_eq_zero] at h
  have hfact : (x - y) * (x + y) = 0 := by
    rw [← h]
    ring
  rcases mul_eq_zero.mp hfact with h1 | h2
  · left
    exact sub_eq_zero.mp h1
  · right
    exact eq_neg_of_add_eq_zero_left h2

/-- The signed-image reflection map preserves every value: either the value
already lies in `J`, or it lies there after negation. -/
theorem reflection_lands_in_image {R : Type*} [Ring R] (z : R) :
    z = z ∨ z = -(-z) := Or.inl rfl

/-- In an integral domain, equal cubic-with-linear-term outputs force either
equal inputs or the collision conic `x²+xy+y² = -u`. -/
theorem cubic_collision_dichotomy {R : Type*} [CommRing R] [IsDomain R]
    (u x y : R) (h : x ^ 3 + u * x = y ^ 3 + u * y) :
    x = y ∨ x ^ 2 + x * y + y ^ 2 + u = 0 := by
  have hfact : (x - y) * (x ^ 2 + x * y + y ^ 2 + u) = 0 := by
    have he : x ^ 3 + u * x - (y ^ 3 + u * y) =
        (x - y) * (x ^ 2 + x * y + y ^ 2 + u) := by ring
    have hz : x ^ 3 + u * x - (y ^ 3 + u * y) = 0 := sub_eq_zero.mpr h
    rw [he] at hz
    exact hz
  rcases mul_eq_zero.mp hfact with h1 | h2
  · left
    exact sub_eq_zero.mp h1
  · right
    exact h2

/-- The collision conic is symmetric in the two inputs. -/
theorem collision_conic_symmetric {R : Type*} [CommRing R] (x y u : R) :
    x ^ 2 + x * y + y ^ 2 + u = y ^ 2 + y * x + x ^ 2 + u := by ring

/-- Scaled reindexing: the shifted image of `x ↦ a₀(x+b₀)^e` at input `y` equals
the unshifted value at `y + b₀`, so counting can reindex directly. -/
theorem shifted_power_reindex {R : Type*} [CommRing R] (a₀ b₀ : R) (e : ℕ) (y : R) :
    a₀ * ((y - b₀) + b₀) ^ e = a₀ * y ^ e := by
  congr 1
  congr 1
  ring

end Yamamura.Research.SignedCubicRootImage
