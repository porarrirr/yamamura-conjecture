module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.SubfieldNormPower

/-- The finite-field subfield norm is the standard geometric power.
This is the subfield power identity used at Frobenius-orbit boundaries. -/
public theorem algebraMap_norm_eq_pow {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] [Finite K'] (x : K') :
    algebraMap K K' (Algebra.norm K x) =
      x ^ ((Nat.card K' - 1) / (Nat.card K - 1)) :=
  FiniteField.algebraMap_norm_eq_pow

end Yamamura.Research.SubfieldNormPower
