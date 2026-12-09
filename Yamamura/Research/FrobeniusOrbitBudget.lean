module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.FrobeniusOrbitBudget

/-- Distinct group-action orbits are either equal or disjoint.  This is the disjointness input
for projected Frobenius-orbit budgets. -/
public theorem orbit_eq_or_disjoint {G X : Type*} [Group G] [MulAction G X] (a b : X) :
    MulAction.orbit G a = MulAction.orbit G b ∨
      Disjoint (MulAction.orbit G a) (MulAction.orbit G b) :=
  MulAction.orbit.eq_or_disjoint a b

/-- The orbit-stabilizer cardinality identity used when weighting equal-length orbit blocks. -/
public theorem card_orbit_mul_card_stabilizer {G X : Type*} [Group G] [MulAction G X]
    (b : X) [Fintype G] [Fintype <| MulAction.orbit G b]
    [Fintype <| MulAction.stabilizer G b] :
    Fintype.card (MulAction.orbit G b) * Fintype.card (MulAction.stabilizer G b) =
      Fintype.card G :=
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group G b

end Yamamura.Research.FrobeniusOrbitBudget
