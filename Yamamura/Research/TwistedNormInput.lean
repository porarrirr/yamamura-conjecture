module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.TwistedNormInput

/-- The order-three twisted norm: product over the Frobenius orbit. -/
public def twistedNorm {R : Type*} [CommRing R] (σ : R →+* R) (x : R) : R :=
  x * σ x * σ (σ x)

/-- The twisted trace: sum over the Frobenius orbit. -/
public def twistedTrace {R : Type*} [CommRing R] (σ : R →+* R) (x : R) : R :=
  x + σ x + σ (σ x)

/-- Twisted norm is multiplicative, the norm identity input. -/
public theorem twistedNorm_mul {R : Type*} [CommRing R] (σ : R →+* R) (x y : R) :
    twistedNorm σ (x * y) = twistedNorm σ x * twistedNorm σ y := by
  simp only [twistedNorm, map_mul]
  ring

/-- Twisted trace is additive, the trace identity input. -/
public theorem twistedTrace_add {R : Type*} [CommRing R] (σ : R →+* R) (x y : R) :
    twistedTrace σ (x + y) = twistedTrace σ x + twistedTrace σ y := by
  simp only [twistedTrace, map_add]
  ring

/-- Twist invariance of the norm along an order-three cycle: applying the
twist permutes the same three factors when `σ³ = id`. -/
public theorem twistedNorm_apply_of_order_three {R : Type*} [CommRing R] (σ : R →+* R)
    (hσ : ∀ z : R, σ (σ (σ z)) = z) (x : R) :
    twistedNorm σ (σ x) = twistedNorm σ x := by
  simp only [twistedNorm]
  rw [hσ x]
  ring

/-- Frobenius-twisted powers collapse at order dividing the conductor offset:
`σ` applied to a fixed point is trivial, the oriented fixed-point input. -/
public theorem twistedNorm_fixed {R : Type*} [CommRing R] (σ : R →+* R) {x : R}
    (hx : σ x = x) :
    twistedNorm σ x = x ^ 3 := by
  simp only [twistedNorm, hx]
  ring

end Yamamura.Research.TwistedNormInput
