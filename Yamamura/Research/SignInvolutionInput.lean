module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.SignInvolutionInput

/-- A square root of `-1` has exact fourth power `1`: the order-four structure
behind the four-way joint sign balance. -/
public theorem pow_four_eq_one_of_sq_neg_one {R : Type*} [CommRing R] {u : R}
    (h : u ^ 2 = -1) :
    u ^ 4 = 1 := by
  have h4 : (u ^ 2) ^ 2 = 1 := by rw [h]; ring
  rwa [← pow_mul] at h4

/-- Multiplication by a square root of `-1` is exactly four-periodic. -/
public theorem mul_sqrt_neg_one_four_periodic {R : Type*} [CommRing R] {u : R}
    (h : u ^ 2 = -1) (x : R) :
    u * (u * (u * (u * x))) = x := by
  have h4 : u ^ 4 = 1 := pow_four_eq_one_of_sq_neg_one h
  have : u * (u * (u * (u * x))) = u ^ 4 * x := by ring
  rw [this, h4, one_mul]

/-- The orbit of `x` under multiplication by `u` is the four sign classes
`x, ux, -x, -ux`. -/
public theorem mul_sqrt_neg_one_sq {R : Type*} [CommRing R] {u : R}
    (h : u ^ 2 = -1) (x : R) :
    u * (u * x) = -x := by
  have : u * (u * x) = u ^ 2 * x := by ring
  rw [this, h]
  ring

/-- Negation is an involution reversing the lower sign while preserving
absolute classes: `−(−t) = t`. -/
public theorem neg_involution {R : Type*} [CommRing R] (t : R) :
    -(-t) = t :=
  neg_neg t

/-- Negation has no fixed points among units in odd residue characteristic:
`-t = t` forces `2t = 0`. -/
public theorem neg_fixed_point_imp_two_mul_zero {R : Type*} [CommRing R] {t : R}
    (h : -t = t) :
    2 * t = 0 := by
  have hsum : t + t = 0 := by
    have hcong := congrArg (t + ·) h
    rw [add_neg_cancel] at hcong
    exact hcong.symm
  rw [two_mul]
  exact hsum

end Yamamura.Research.SignInvolutionInput
