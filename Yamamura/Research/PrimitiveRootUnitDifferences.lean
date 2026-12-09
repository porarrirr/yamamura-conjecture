module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.PrimitiveRootUnitDifferences

/-- Exactness of the order of a primitive root. -/
public theorem primitiveRoot_exact_order {M : Type*} [CommMonoid M]
    {z : M} {n : ℕ} (hz : IsPrimitiveRoot z n) : n = orderOf z :=
  hz.eq_orderOf

/-- In an integral domain, shifted powers whose exponent difference is coprime to the
primitive-root order differ from `z - 1` only by a unit.  This is the root-separation
input later transported through the coprime-factor CRT decomposition. -/
public theorem associated_shifted_root_difference {R : Type*} [CommRing R] [IsDomain R]
    {z : R} {n i j : ℕ} (hz : IsPrimitiveRoot z n) (hn : 2 ≤ n) (hj : j.Coprime n) :
    Associated (z - 1) (z ^ (i + j) - z ^ i) :=
  hz.associated_pow_add_sub_sub_one hn i hj

end Yamamura.Research.PrimitiveRootUnitDifferences
