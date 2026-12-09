import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

namespace Yamamura.Research.ShallowCofactorResultant

/-- The complete tame block vanishes after reduction. -/
theorem tame_block {R : Type*} [Field R] (z : R) (m : ℕ)
    (hm : z ^ m = 1) (hz : z ≠ 1) : ∑ i ∈ Finset.range m, z ^ i = 0 := by
  have h := geom_sum_mul z m
  rw [hm, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz)

/-- Zero-order reduction of integral reciprocal denominators. -/
theorem inverse_same_residue {R : Type*} [CommRing R] {a b i j : R}
    (ha : a*i=1) (hb : b*j=1) (h : a=b) : i=j := by
  calc
    i = (b*j)*i := by rw [hb, one_mul]
    _ = (a*i)*j := by rw [h]; ring
    _ = j := by rw [ha, one_mul]

end Yamamura.Research.ShallowCofactorResultant
