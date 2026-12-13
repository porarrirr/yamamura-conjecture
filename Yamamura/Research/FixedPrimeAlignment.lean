module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.Ring.Defs

/-! # Comparing the two norm factors at the same prime square

The application uses the additive group of binary words. A single unit in
the truncated polynomial ring acts on all upper words at once.
-/

public section
namespace Yamamura.Research.FixedPrimeAlignment

variable {ι U V : Type*}

/-- Two intersecting congruence classes with nested precisions are nested.
Choose a class of maximal precision to obtain simultaneous consistency. -/
theorem simultaneous [Nonempty U] (s : Finset ι) (C : ι → Set U)
    (prec : ι → ℕ)
    (nest : ∀ i ∈ s, ∀ j ∈ s, prec j ≤ prec i →
      ∀ x ∈ C i, x ∈ C j → C i ⊆ C j)
    (pair : ∀ i ∈ s, ∀ j ∈ s, ∃ x ∈ C i, x ∈ C j) :
    ∃ x : U, ∀ i ∈ s, x ∈ C i := by
  by_cases h : s.Nonempty
  · obtain ⟨i, hi, best⟩ := s.exists_max_image prec h
    obtain ⟨x, hx, _⟩ := pair i hi i hi
    refine ⟨x, fun j hj => ?_⟩
    obtain ⟨y, hy, hz⟩ := pair i hi j hj
    exact nest i hi j hj (best j hj) y hy hz hx
  · obtain ⟨x⟩ := ‹Nonempty U›
    exact ⟨x, fun i hi => (h ⟨i, hi⟩).elim⟩

/-- A nonzero sum for every common multiplier forces an obstruction at
one site (i = j) or two sites. The empty family is allowed. -/
theorem at_most_two [Nonempty U] [AddCommMonoid V] (s : Finset ι)
    (row : ι → U → V) (prec : ι → ℕ)
    (forced : ∀ x, ∑ i ∈ s, row i x ≠ 0)
    (nest : ∀ i ∈ s, ∀ j ∈ s, prec j ≤ prec i →
      ∀ x, row i x = 0 → row j x = 0 →
      ∀ y, row i y = 0 → row j y = 0) :
    ∃ i ∈ s, ∃ j ∈ s, ¬ ∃ x, row i x = 0 ∧ row j x = 0 := by
  classical
  by_contra h
  have pair : ∀ i ∈ s, ∀ j ∈ s, ∃ x, row i x = 0 ∧ row j x = 0 := by
    intro i hi j hj
    by_contra hx
    exact h ⟨i, hi, j, hj, hx⟩
  obtain ⟨x, hx⟩ := simultaneous s (fun i => {u | row i u = 0}) prec
    (fun i hi j hj hle u hu hv _ hw => nest i hi j hj hle u hu hv _ hw) pair
  exact forced x (Finset.sum_eq_zero fun i hi => hx i hi)

/-- If the contributions agree on all collision primes, at least one
prime outside that set must break the equality of valuation parities. -/
theorem parity_witness [AddCommMonoid V] (s : Finset ι)
    (row : ι → V) (lower upper : ι → ℕ)
    (forced : ∑ i ∈ s, row i ≠ 0)
    (cancel : ∀ i ∈ s, lower i % 2 = upper i % 2 → row i = 0) :
    ∃ i ∈ s, lower i % 2 ≠ upper i % 2 := by
  classical
  by_contra h
  refine forced (Finset.sum_eq_zero fun i hi => cancel i hi ?_)
  by_contra he
  exact h ⟨i, hi, he⟩

end Yamamura.Research.FixedPrimeAlignment
