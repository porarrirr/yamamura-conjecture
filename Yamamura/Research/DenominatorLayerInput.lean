module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.DenominatorLayerInput

/-- The denominator-layer cancellation core: `(x − 1)` times the geometric sum
collapses to `x^n − 1`. -/
public theorem geom_mul_sub {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 :=
  mul_geom_sum x n

/-- Telescoping ratio products: the product of consecutive ratios collapses to
the endpoint ratio, the two-digit root product input. -/
public theorem prod_ratio_telescope {G : Type*} [CommGroup G] (f : ℕ → G) (n : ℕ) :
    ∏ i ∈ Finset.range n, (f (i + 1) / f i) = f n / f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    calc (f n / f 0) * (f (n + 1) / f n)
        = (f (n + 1) / f n) * (f n / f 0) := mul_comm _ _
      _ = f (n + 1) / f 0 := div_mul_div_cancel _ _ _

/-- Nonzero denominator extraction: if `x^n ≠ 1` the geometric denominator
`x − 1` times the sum is nonzero, so cancellation is legitimate at the layer. -/
public theorem geom_denom_nonzero {F : Type*} [Field F] {x : F} {n : ℕ}
    (hx : x ^ n ≠ 1) :
    (x - 1) * ∑ i ∈ Finset.range n, x ^ i ≠ 0 := by
  rw [geom_mul_sub]
  exact sub_ne_zero.mpr hx

end Yamamura.Research.DenominatorLayerInput
