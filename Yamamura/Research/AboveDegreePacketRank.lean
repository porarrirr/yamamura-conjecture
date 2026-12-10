module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.AboveDegreePacketRank

open Matrix

/-- Relative norm in the cubic algebra with z^3=t, over an arbitrary
commutative ring. Column j represents multiplication by z^j. -/
theorem cubic_norm {R : Type*} [CommRing R] (t u v w : R) :
    Matrix.det !![u,t*w,t*v; v,u,t*w; w,v,u] =
      u^3 + t*v^3 + t^2*w^3 - 3*t*u*v*w := by
  simp [Matrix.det_fin_three]
  ring

/-- Unknown small lower-packet corrections do not change the rank of
the three high-packet signatures. -/
theorem corrected_signatures_force_rank (a b c u v : Bool)
    (h1 : b = false)
    (h2 : Bool.xor (u && b) c = false)
    (h3 : Bool.xor a (v && b) = false) :
    a = false ∧ b = false ∧ c = false := by
  subst b
  simp_all

theorem anchor_numeric :
    (9*1709^2 : ℕ) = 26286129 ∧
    (5127 : ℕ)^2 = 26286129 ∧
    26286129 / 5128 < (3*1709 : ℕ) ∧
    ((20509 : ℕ) % 59)^29 % 59 = 1 ∧
    ((133303 : ℕ) % 59)^29 % 59 = 1 := by decide

end Yamamura.AboveDegreePacketRank
