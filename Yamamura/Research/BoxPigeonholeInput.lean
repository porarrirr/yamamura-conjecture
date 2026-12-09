module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.BoxPigeonholeInput

/-- The finite-box pigeonhole input: if more indices are mapped into a smaller
box, two distinct indices collide. This is the simultaneous box recurrence
input for the growing-cutoff obstruction. -/
public theorem exists_ne_map_eq_of_card_lt {ι κ : Type*} [DecidableEq κ]
    {s : Finset ι} {t : Finset κ} {f : ι → κ}
    (hf : ∀ x ∈ s, f x ∈ t) (hcard : t.card < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y := by
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hf
  exact ⟨x, hx, y, hy, hxy, hfxy⟩

/-- Colliding indices have a positive difference: `i ≠ j` with `i ≤ j` gives
`0 < j - i`, the positive-index-difference input for the recurrence step. -/
public theorem pos_sub_of_le_ne {i j : ℕ} (hle : i ≤ j) (hne : i ≠ j) :
    0 < j - i := by
  omega

end Yamamura.Research.BoxPigeonholeInput
