module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Yamamura.Research.CollisionNormBlocks

/-- Summing an inflated bit over an odd-size fibre recovers it. -/
theorem odd_fibre (k : ℕ) (z : ZMod 2) :
    (∑ _i : Fin (2*k+1), z) = z := by
  have h : (2 : ZMod 2) = 0 := by decide
  simp [Finset.sum_const, nsmul_eq_mul, h]

/-- Separate any word into its inflated descended word and the kernel of averaging. -/
theorem kernel_part {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (avg : V →+ W) (inflate : W → V) (h : ∀ x, avg (inflate x) = x) (v : V) :
    avg (v - inflate (avg v)) = 0 := by
  rw [map_sub, h, sub_self]

/-- Once the unit-character word is invertible, mixed data determine the
valuation word by multiplying by its inverse. -/
theorem recover_left {R : Type*} [CommRing R]
    (u inv e f : R) (h : inv*u=1) (hef : u*e=u*f) : e=f := by
  have h' := congrArg (inv * ·) hef
  simpa only [← mul_assoc, h, one_mul] using h'

end Yamamura.Research.CollisionNormBlocks
