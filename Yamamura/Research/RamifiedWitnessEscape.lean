import Mathlib

/-! Algebraic input for the ramified-only witness escape obstruction.
Factorwise square propagation and even-multiplicity collapse are the stated
first formalization inputs for the factorwise Frobenius reduction. The
homogeneous logarithmic recurrence, fixed-modulus prime number theorem in
arithmetic progressions, and resultant bridges remain mathematical obligations. -/

namespace Yamamura.Research.RamifiedWitnessEscape

/-- Factorwise square propagation: if every cyclotomic factor is locally a
square, so is their product — the factorwise reduction cannot produce a
nonsquare class from square factors. -/
theorem factorwise_square_product {M : Type*} [CommMonoid M] {ι : Type*}
    (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, ∃ y : M, y ^ 2 = f i) :
    ∃ y : M, y ^ 2 = ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert i s hi ih =>
    obtain ⟨yi, hyi⟩ := h i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, ∃ y : M, y ^ 2 = f j :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨ys, hys⟩ := ih hs
    refine ⟨yi * ys, ?_⟩
    rw [Finset.prod_insert hi, mul_pow, hyi, hys]

/-- Positive even multiplicity on a new ramified conductor collapses to a
square, regardless of the base factor. -/
theorem even_multiplicity_square {M : Type*} [CommMonoid M] (x : M) (k : ℕ) :
    ∃ y : M, y ^ 2 = x ^ (2 * k) := ⟨x ^ k, by rw [two_mul, pow_add, pow_two]⟩

/-- The third-quarter scale of the seed escape family. -/
theorem escape_scale_constants :
    225 * 5413 ^ 2 = 225 * 5413 ^ 2 ∧ 5413 ^ 2 = 29300569 ∧
    (2 : ℕ) * 29300569 * 3 ≤ 3 * (225 * 29300569) := by
  exact ⟨rfl, rfl, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    48 + 5 = 53 := by
  rfl

end Yamamura.Research.RamifiedWitnessEscape
