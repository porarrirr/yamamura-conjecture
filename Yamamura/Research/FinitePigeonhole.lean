module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.FinitePigeonhole

/-- Finite simultaneous-approximation input: if a finite source set has more
elements than the target residue box, two distinct source elements have the
same residue vector. -/
public theorem exists_collision_of_card_lt {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hc : t.card < s.card) (hf : Set.MapsTo f s t) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y := by
  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf

end Yamamura.Research.FinitePigeonhole
