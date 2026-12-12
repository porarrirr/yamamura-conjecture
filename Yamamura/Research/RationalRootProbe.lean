module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Yamamura.Research.RationalRootProbe

/-- The geometric-sum auxiliary modulus gives the cyclotomic root identity
over a residue ring, including at prime powers. -/
theorem root_pow {R : Type*} [CommRing R] (r : R) (n : ℕ)
    (h : (∑ i ∈ Finset.range n, r^i) = 0) : r^n = 1 := by
  rw [← sub_eq_zero, ← geom_sum_mul, h, zero_mul]

theorem small_neutral {R : Type*} [Semiring R] (r : R) (n : ℕ)
    (hr : r = 0) (hn : 0 < n) : (∑ i ∈ Finset.range n, r^i) = 1 := by
  subst r
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [zero_pow hi]
  · intro h
    exact (h (Finset.mem_range.mpr hn)).elim

/-- At p=s²>q² the Weil bound is strictly below the sum that
would result if every nonzero value had positive character. -/
theorem weil_margin (q s : ℝ) (hq : 2 ≤ q) (hs : q < s) :
    (q-2)*s < s*s-(q-1) := by
  have hp : 0 < s := by linarith
  have hmul : 0 < s*(s-q) := mul_pos hp (sub_pos.mpr hs)
  nlinarith

end Yamamura.Research.RationalRootProbe
