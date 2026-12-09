module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.AffineMultiplierOrder

/-- Iterate of the affine map `x ↦ u*x+v`. -/
public def affineIter {R : Type*} [CommRing R] (u v : R) : ℕ → R → R
  | 0, x => x
  | t + 1, x => u * affineIter u v t x + v

/-- After centering at the fixed point `c`, affine iteration is multiplication
by the multiplier power `u^t`.  This is the algebraic core of affine-cluster
inertia order. -/
public theorem affineIter_sub_center {R : Type*} [CommRing R]
    (u v c : R) (hc : (1 - u) * c = v) (t : ℕ) (x : R) :
    affineIter u v t x - c = u ^ t * (x - c) := by
  induction t generalizing x with
  | zero => simp [affineIter]
  | succ t ih =>
    rw [affineIter]
    calc
      u * affineIter u v t x + v - c
          = u * (affineIter u v t x - c) := by
            have hv : v = c - u * c := by linear_combination -hc
            rw [hv]
            ring
      _ = u * (u ^ t * (x - c)) := by rw [ih]
      _ = u ^ (t + 1) * (x - c) := by rw [pow_succ]; ring

/-- If the multiplier has order dividing `t`, the `t`-fold affine iterate fixes
every point. -/
public theorem affineIter_eq_self_of_mul_pow_eq_one {R : Type*} [CommRing R]
    (u v c : R) (hc : (1 - u) * c = v) {t : ℕ} (hu : u ^ t = 1) (x : R) :
    affineIter u v t x = x := by
  have h := affineIter_sub_center u v c hc t x
  rw [hu, one_mul, sub_eq_iff_eq_add, sub_add_cancel] at h
  exact h

end Yamamura.Research.AffineMultiplierOrder
