module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Push

@[expose] public section

namespace Yamamura.Research.RealProbeSpectrum

/-- Over a commutative spectral quotient, a unit detected in the first row
forces a common multiplier, and gives injectivity for the second row. -/
theorem common_probe {R : Type*} [CommRing R] {lower upper probe a : R}
    (hmark : IsUnit a) (hl : lower * probe = a) (hu : upper * probe = 0) :
    IsUnit lower ∧ IsUnit probe ∧ upper = 0 := by
  have h : IsUnit (lower * probe) := hl.symm ▸ hmark
  obtain ⟨v, hv⟩ := h
  have hh : lower * probe * (↑(v⁻¹) : R) = 1 := by
    rw [← hv, Units.mul_inv]
  have hL : IsUnit lower := IsUnit.of_mul_eq_one (probe * (↑(v⁻¹) : R)) (by
    simpa only [mul_assoc] using hh)
  have hP : IsUnit probe := IsUnit.of_mul_eq_one (lower * (↑(v⁻¹) : R)) (by
    rw [← mul_assoc, mul_comm probe lower, hh])
  have he : upper * (lower * probe * (↑(v⁻¹) : R)) = 0 := by
    calc
      _ = lower * (upper * probe) * (↑(v⁻¹) : R) := by ac_rfl
      _ = 0 := by rw [hu, mul_zero, zero_mul]
  rw [hh, mul_one] at he
  exact ⟨hL, hP, he⟩

/-- In a nonzero additive row/column word, a nonzero entry supplies either
an entire nonzero row or a nonzero column entry in every zero row position.
Equivalent rectangle form, used when a sparse word has an empty row and column. -/
theorem rectangle_isolation {I J : Type*} (v : I → J → ZMod 2)
    (rect : ∀ i i' j j', v i j + v i' j + v i j' + v i' j' = 0)
    (i i' : I) (j j' : J) (hi : ∀ y, v i' y = 0)
    (hj : ∀ x, v x j' = 0) : v i j = 0 := by
  simpa [hi, hj] using rect i i' j j'

theorem support_covers_axis {I J : Type*} (v : I → J → ZMod 2)
    (rect : ∀ i i' j j', v i j + v i' j + v i j' + v i' j' = 0)
    (hn : ∃ i j, v i j ≠ 0) :
    (∀ i, ∃ j, v i j ≠ 0) ∨ (∀ j, ∃ i, v i j ≠ 0) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨⟨i', hi⟩, ⟨j', hj⟩⟩ := h
  obtain ⟨i, j, hv⟩ := hn
  exact hv (rectangle_isolation v rect i i' j j' hi hj)

end Yamamura.Research.RealProbeSpectrum
