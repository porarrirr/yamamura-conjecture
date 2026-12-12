import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NormNum

namespace Yamamura.Research.InverseAngularUnitCeiling

/-- A real input has trivial Euler character in the quadratic residue extension. -/
theorem real_euler {F : Type*} [Field F] (u : F) (m : ℕ)
    (h : u ^ (2*m) = 1) : u ^ (2*m*(m+1)) = 1 := by
  rw [pow_mul, h, one_pow]

/-- An anti-real input has an Euler bit depending only on the fixed field size. -/
theorem anti_euler {F : Type*} [Field F] (u : F) (m : ℕ)
    (h : u ^ (2*m) = -1) : u ^ (2*m*(m+1)) = (-1 : F) ^ (m+1) := by
  rw [pow_mul, h]

def mpow (m a k : ℕ) : ℕ :=
  ((List.range 20).foldl (fun (r, b, e) _ =>
    ((if e % 2 = 1 then r*b else r) % m, b*b % m, e/2))
    (1, a, k)).1

theorem square_hasse_anchor :
    8*2 % 19 = 16 ∧ mpow 19 16 9 = 1 ∧
    mpow 19 8 9 = 18 ∧ mpow 19 17 9 = 1 := by decide

theorem real_probe_norm : 4602^2+4602-1 = 5*19*222979 := by decide

theorem dual_anchor :
    mpow 222979 35074 111489 = 222978 ∧
    mpow 222979 198830 111489 = 222978 := by decide

theorem real_probe_counter_norm : 10302^2+10302-1 = 5*19*1117279 := by decide

theorem dual_counter_anchor :
    mpow 1117279 851958 558639 = 1117278 ∧
    mpow 1117279 961755 558639 = 1 := by decide

end Yamamura.Research.InverseAngularUnitCeiling
