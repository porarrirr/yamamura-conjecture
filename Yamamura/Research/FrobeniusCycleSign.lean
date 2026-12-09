module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.FrobeniusCycleSign

open Equiv

/-- A genuine transposition in a finite permutation action has sign `-1`.
This is the parity input used when a Frobenius cycle profile contains a
unique even cycle of length two. -/
public theorem transposition_sign {α : Type*} [DecidableEq α] [Fintype α]
    {x y : α} (hxy : x ≠ y) :
    Perm.sign (swap x y) = -1 := by
  exact Perm.sign_swap hxy

/-- Consequently a transposition is not in the alternating kernel of the
sign homomorphism. -/
public theorem transposition_sign_ne_one {α : Type*} [DecidableEq α] [Fintype α]
    {x y : α} (hxy : x ≠ y) :
    Perm.sign (swap x y) ≠ 1 := by
  rw [transposition_sign hxy]
  norm_num

end Yamamura.Research.FrobeniusCycleSign
