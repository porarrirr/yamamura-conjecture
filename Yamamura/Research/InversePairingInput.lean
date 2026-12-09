module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.InversePairingInput

/-- Right multiplication by a group element is a bijection: the residue-class
bijection input for the inverse-Frobenius alignment of harmonic coefficients. -/
public theorem mul_right_bijective {G : Type*} [Group G] (g : G) :
    Function.Bijective (· * g) :=
  (Equiv.mulRight g).bijective

/-- Left multiplication by a group element is a bijection. -/
public theorem mul_left_bijective {G : Type*} [Group G] (g : G) :
    Function.Bijective (g * ·) :=
  (Equiv.mulLeft g).bijective

/-- Inversion is an involution on any group. -/
public theorem inv_involution {G : Type*} [Group G] (x : G) :
    (x⁻¹)⁻¹ = x :=
  inv_inv x

/-- The fixed points of inversion are exactly the self-inverse (order ≤ 2)
elements: `x⁻¹ = x` iff `x² = 1`. -/
public theorem inv_eq_self_iff_sq_one {G : Type*} [Group G] (x : G) :
    x⁻¹ = x ↔ x ^ 2 = 1 := by
  constructor
  · intro h
    have : x * x = 1 := by
      calc x * x = x * x⁻¹ := by rw [h]
        _ = 1 := mul_inv_cancel x
    rw [pow_two]
    exact this
  · intro h
    have : x * x = 1 := by rwa [pow_two] at h
    calc x⁻¹ = x⁻¹ * (x * x) := by rw [this, mul_one]
      _ = (x⁻¹ * x) * x := by rw [mul_assoc]
      _ = x := by rw [inv_mul_cancel, one_mul]

/-- The inverse-pair sum is invariant under inversion: the summand indexed by
an inverse pair `x, x⁻¹` is symmetric. This is the inverse-pair sum input for
the harmonic coefficient stabilization. -/
public theorem inverse_pair_sum_symmetric {G : Type*} [Group G] {A : Type*} [AddCommMonoid A]
    (f : G → A) (x : G) :
    f x + f x⁻¹ = f x⁻¹ + f x :=
  add_comm _ _

/-- Eventual period-four input: squaring twice is fourth power, so any
squareclass depending only on the parity pair of inflation exponents is
periodic with period dividing 4. -/
public theorem pow_four_iterate {M : Type*} [Monoid M] (x : M) (k : ℕ) :
    x ^ (4 * k) = (x ^ 4) ^ k := by
  rw [pow_mul]

end Yamamura.Research.InversePairingInput
