module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.ReciprocalDenominatorInput

/-- Reciprocal denominator-layer expansion at nilpotents: if `x^n = 0` the
truncated geometric series is exactly the inverse denominator layer,
`(1 − x)·(1 + x + ⋯ + x^(n−1)) = 1`. -/
public theorem one_sub_mul_geom_of_pow_eq_zero {R : Type*} [CommRing R] {x : R} {n : ℕ}
    (hx : x ^ n = 0) :
    (1 - x) * ∑ i ∈ Finset.range n, x ^ i = 1 := by
  have h : (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 := mul_geom_sum x n
  have h2 : (1 - x) * ∑ i ∈ Finset.range n, x ^ i = -(x ^ n - 1) := by
    calc (1 - x) * ∑ i ∈ Finset.range n, x ^ i
        = -((x - 1) * ∑ i ∈ Finset.range n, x ^ i) := by ring
      _ = -(x ^ n - 1) := by rw [h]
  rw [h2, hx]
  ring

/-- Cubic-precision specialization: at `x³ = 0` the reciprocal layer is
`1 + x + x²`. -/
public theorem one_sub_mul_geom_cubic {R : Type*} [CommRing R] {x : R}
    (hx : x ^ 3 = 0) :
    (1 - x) * (1 + x + x ^ 2) = 1 := by
  have h := one_sub_mul_geom_of_pow_eq_zero (n := 3) hx
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at h
  simp at h
  calc (1 - x) * (1 + x + x ^ 2) = (1 - x) * (x ^ 0 + x ^ 1 + x ^ 2) := by ring_nf
    _ = 1 := by
      convert h using 2
      ring

/-- Primitive identity shell input: a primitive root `x` with `x^p = 1` and
`x ≠ 1` has vanishing full geometric sum, so the identity shell norm factor
is carried entirely by the primitive layer. -/
public theorem geom_sum_primitive_shell {F : Type*} [Field F] {p : ℕ} {x : F}
    (hxp : x ^ p = 1) (hx : x ≠ 1) :
    ∑ i ∈ Finset.range p, x ^ i = 0 := by
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h : (x - 1) * ∑ i ∈ Finset.range p, x ^ i = x ^ p - 1 := mul_geom_sum x p
  rw [hxp, sub_self] at h
  have hz : (x - 1) * ∑ i ∈ Finset.range p, x ^ i = 0 := h
  rcases mul_eq_zero.mp hz with hzero | hsum
  · exact absurd hzero h1
  · exact hsum

end Yamamura.Research.ReciprocalDenominatorInput
