module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research

/-- At an inverse-stable stationary orbit, vanishing of the normalized
anti-reciprocal coordinate forces the normalized quadratic norm to be square. -/
theorem trace_angular_square_of_anti_zero {K : Type*} [Field K]
    {t s a b : K} (hs : s ^ 2 = t + 2) (ha : a = s ^ 2 * b) :
    a ^ 2 - (t ^ 2 - 4) * b ^ 2 = (2 * s * b) ^ 2 := by
  rw [ha]
  calc
    (s ^ 2 * b) ^ 2 - (t ^ 2 - 4) * b ^ 2 =
        ((s ^ 2) ^ 2 - (t ^ 2 - 4)) * b ^ 2 := by ring
    _ = 4 * s ^ 2 * b ^ 2 := by rw [hs]; ring
    _ = (2 * s * b) ^ 2 := by ring

/-- The anti-reciprocal coordinate is invariant under the actual
constant-shift line in the trace packet. -/
theorem trace_angular_anti_shift_invariant {K : Type*} [Field K]
    {a b s c : K} (hs : s ≠ 0) :
    (a + c * s) - s ^ 2 * (b + c / s) = a - s ^ 2 * b := by
  field_simp
  ring

/-- Discriminant of the monic cubic produced by local Weierstrass preparation. -/
def localCubicDisc {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c

/-- After the constant-leading \(u^2\) is removed the other terms all carry
one extra factor \(u\). -/
theorem local_cubic_constant_leading {R : Type*} [CommRing R] (u a b c : R) :
    localCubicDisc (u*a) (u*b) (u*c) =
      u^2 * (-27*c^2 + u *
        (u*a^2*b^2 - 4*b^3 - 4*u*a^3*c + 18*a*b*c)) := by
  unfold localCubicDisc
  ring

/-- Depth-one slope dominance forces the leading normalized cubic word
to be minus four times a cube. -/
theorem local_cubic_slope_leading {R : Type*} [CommRing R] (u a b c : R) :
    localCubicDisc (u*a) (u*b) (u^2*c) =
      u^3 * (-4*b^3 + u *
        (a^2*b^2 - 4*u*a^3*c - 27*c^2 + 18*a*b*c)) := by
  unfold localCubicDisc
  ring

/-- The real part of the harmonic integral kernel is strictly increasing
in the cosine coordinate. -/
theorem trace_real_kernel_lt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r x y : K} (hr0 : 0 ≤ r) (hr1 : r < 1) (hxy : x < y) (hy : y ≤ 1) :
    (x-r) / (1+r^2-2*r*x) < (y-r) / (1+r^2-2*r*y) := by
  have hxr : 0 ≤ r * (1-x) := mul_nonneg hr0 (by linarith)
  have hyr : 0 ≤ r * (1-y) := mul_nonneg hr0 (by linarith)
  have hrs : 0 < (1-r)^2 := pow_pos (by linarith) 2
  have hxden : 0 < 1+r^2-2*r*x := by nlinarith
  have hyden : 0 < 1+r^2-2*r*y := by nlinarith
  apply (div_lt_div_iff₀ hxden hyden).2
  have hrr : 0 < (1-r)*(1+r) := mul_pos (by linarith) (by linarith)
  have hprod : 0 < (y-x) * ((1-r)*(1+r)) := mul_pos (by linarith) hrr
  nlinarith only [hprod]

end Yamamura.Research
