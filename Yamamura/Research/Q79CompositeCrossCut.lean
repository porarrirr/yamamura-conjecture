module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.Q79CompositeCrossCut

/-- The projected integral Bezout identity is a unit certificate in
each residue field, without factoring the ambient modulus. -/
theorem exact_bezout_projects {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u v a b : R) (h : u*a+v*b=1) :
    f u*f a+f v*f b=1 := by
  simpa only [map_add,map_mul,map_one] using congrArg f h

theorem no_common_zero {K : Type*} [Field K] (u v a b : K)
    (h : u*a+v*b=1) : ¬ (a=0 ∧ b=0) := by
  rintro ⟨rfl,rfl⟩
  simp at h

theorem exact_degree :
    Nat.Prime 79 ∧ Nat.Prime 317 ∧ 6241=79^2 ∧
    (317:ℕ)%79=1 ∧ (317:ℕ)%6241≠1 := by norm_num

end Yamamura.Research.Q79CompositeCrossCut
