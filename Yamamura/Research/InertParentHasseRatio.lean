module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Ring.Commute

@[expose] public section

namespace Yamamura.Research.InertParentHasseRatio

/-- A single rational parent in an odd relative degree has matching
upper and lower depth parities if the total valuation is even. -/
theorem parent_depth_matching (q d e : ℕ) (hq : q%2=1)
    (h : (q*d+e)%2=0) : d%2=e%2 := by
  simp only [Nat.add_mod,Nat.mul_mod,hq,one_mul,Nat.mod_mod] at h
  omega

/-- The product of the parent and whole-fibre markers is a square. -/
theorem parent_and_fibre_square {R : Type*} [CommRing R]
    (y u : R) (h : u=1-y) : ∃ v : R, (1-y)*u=v^2 := by
  exact ⟨1-y, by rw [h,pow_two]⟩

/-- The inversion relation gives the universal even-Frobenius marker. -/
theorem even_parent_marker {K : Type*} [Field K] (k : ℕ) (y : K)
    (h : (1-y)^(2*k) = -(y⁻¹))
    (hy : y^(k+1) = 1) :
    (1-y)^((2*k)*(k+1)) = (-1:K)^(k+1) := by
  rw [pow_mul,h,neg_pow,inv_pow,hy,inv_one]
  simp [mul_comm]

end Yamamura.Research.InertParentHasseRatio
