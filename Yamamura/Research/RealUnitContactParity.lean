import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring

namespace Yamamura.Research.RealUnitContactParity

open scoped BigOperators

/-- In the cyclotomic integer application, the two geometric sums are
integral. With ab = 1 modulo the conductor their product gives the inverse,
not just an element with a nonzero norm. -/
theorem geom_unit_inverse {R : Type*} [CommRing R] [IsDomain R]
    (z : R) (a b : ℕ) (h : z ≠ 1) (hab : z ^ (a*b) = z) :
    (∑ i ∈ Finset.range a, z ^ i) *
      (∑ i ∈ Finset.range b, (z ^ a) ^ i) = 1 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  calc
    _ = (∑ i ∈ Finset.range b, (z ^ a) ^ i) *
          ((∑ i ∈ Finset.range a, z ^ i) * (z - 1)) := by ring
    _ = (z ^ a) ^ b - 1 := by rw [geom_sum_mul, geom_sum_mul]
    _ = 1 * (z - 1) := by rw [← pow_mul, hab, one_mul]

/-- Paired dyadic normalized harmonic elements have the same mod-4
coefficient. The relative norm is therefore 1 mod 4. -/
theorem paired_mod_four {R : Type*} [CommRing R] (h a b : R) :
    (1 + 2*h + 4*a) * (1 + 2*h + 4*b) =
      1 + 4 * (h+h^2+a+b+2*h*(a+b)+4*a*b) := by ring

/-- The finite product step after the Hilbert product formula. -/
theorem another_negative_place {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι) (f : ι → ℤ) (hx : x ∈ s)
    (hprod : (∏ i ∈ s, f i) = 1) (hneg : f x = -1) :
    ∃ y ∈ s.erase x, f y ≠ 1 := by
  by_contra! h
  have he : (∏ i ∈ s.erase x, f i) = 1 :=
    Finset.prod_eq_one h
  have hm := Finset.prod_erase_mul s f hx
  rw [he, hneg, hprod, one_mul] at hm
  exact (by decide : (-1 : ℤ) ≠ 1) hm

/-- Characters on the four packets, using their recorded order 9,27,63,189. -/
def rowSign (width mask row : Nat) : Bool :=
  (List.range width).foldl
    (fun b i => xor b (mask.testBit i && row.testBit i)) false

/-- Each nonempty packet selection is detected by at least one marker.
The arithmetic resultant replay ties these four masks to the local units. -/
theorem four_marker_rows_separate :
    ∀ k : Fin 16, k.val ≠ 0 →
      [4, 14, 13, 6].any (rowSign 4 k.val) = true := by decide

def withTotalSign (word row index : Nat) : Nat :=
  row + if word.testBit index then 16 else 0

/-- The marker at 79 adds the complete norm as a fifth independent column
when the complete sign at 79 opposes the product of signs at 13,37,71. -/
theorem five_marker_rows_separate :
    ∀ (w : Fin 16) (t : Bool),
      xor (xor (w.val.testBit 0) (w.val.testBit 2)) (w.val.testBit 3) ≠ t →
    ∀ k : Fin 32, k.val ≠ 0 →
      [withTotalSign w.val 4 0, withTotalSign w.val 14 1,
        withTotalSign w.val 13 2, withTotalSign w.val 6 3, if t then 31 else 15].any
          (rowSign 5 k.val) = true := by decide

end Yamamura.Research.RealUnitContactParity
