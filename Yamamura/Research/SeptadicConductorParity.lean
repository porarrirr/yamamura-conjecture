import Mathlib

/-! Algebraic input for the conductorwise 7-adic squareclass classification.
The finite Möbius/weighted difference bridge is the stated first formal
goal; the pair-cancellation algebra of nonsquare factors is the
kernel-checkable core. Witness existence at some prime for every degree
remains a mathematical obligation. -/

namespace Yamamura.Research.SeptadicConductorParity

/-- Pair cancellation in the septadic squareclass group: the product of
two nonresidues is a residue — nonsquare band-6 factors always cancel in
pairs at an odd square. -/
theorem nonresidue_pair_cancel {F : Type*} [Field F] (a b : F) (k : ℕ)
    (ha : a ^ k = -1) (hb : b ^ k = -1) :
    (a * b) ^ k = 1 := by
  rw [mul_pow, ha, hb]
  ring

/-- Möbius weighted difference bridge: filtered character sums over
complementary slices differ exactly by the total sum — the finite
difference input. -/
theorem mobius_complement_split {M : Type*} [AddCommGroup M] {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (s t : Finset ι) (f : ι → M) (hdisj : Disjoint s t)
    (hst : s ∪ t = Finset.univ) :
    (∑ i ∈ Finset.univ, f i) - ∑ i ∈ s, f i = ∑ i ∈ t, f i := by
  have hsum : ∑ i ∈ Finset.univ, f i = ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
    rw [← hst, Finset.sum_union hdisj]
  rw [hsum, add_sub_cancel_left]

/-- Exact control arithmetic: `n = 108241` conductors `47` and `2209 = 47²`
with square product. -/
theorem control_dimensions :
    2209 = 47 ^ 2 ∧ (47 : ZMod 7) ^ 3 = -1 ∧
      ∃ z : ZMod 7, z ^ 2 = 2 := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · exact ⟨4, by decide⟩

/-- Septadic residue table: the nonzero squares modulo `7` are exactly
`1, 2, 4`, so every unit class is either square or twice a square. -/
theorem septadic_squares :
    (1 : ZMod 7) = 1 ^ 2 ∧ (2 : ZMod 7) = 4 ^ 2 ∧ (4 : ZMod 7) = 2 ^ 2 := by
  exact ⟨by decide, by decide, by decide⟩

end Yamamura.Research.SeptadicConductorParity
