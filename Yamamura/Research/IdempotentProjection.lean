module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.IdempotentProjection

/-- An idempotent splits every ring element into invariant image and kernel
components.  This is the basic algebraic projection used before lifting a
separable tame idempotent. -/
public theorem idempotent_decomposition {R : Type*} [CommRing R] {e x : R}
    (he : e * e = e) :
    x = e * x + (1 - e) * x ∧
      e * (e * x) = e * x ∧
      e * ((1 - e) * x) = 0 := by
  constructor
  · ring
  constructor
  · rw [← mul_assoc, he]
  · have h : e * (1 - e) = 0 := by
      rw [mul_sub, mul_one, he, sub_self]
    rw [← mul_assoc, h, zero_mul]

end Yamamura.Research.IdempotentProjection
