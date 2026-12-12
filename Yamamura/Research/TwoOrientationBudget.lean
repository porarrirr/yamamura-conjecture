import Mathlib.Data.Fin.Basic

namespace Yamamura.Research.TwoOrientationBudget

def relevant (r : Fin 8) : Prop := r = 3 ∨ r = 5 ∨ r = 7
def marked (r : Fin 8) : Prop := r = 3 ∨ r = 5

def charge (r : Fin 8) (odd : Bool) : Fin 8 := if odd then r else 1

instance (r : Fin 8) : Decidable (relevant r) := by
  unfold relevant
  infer_instance

instance (r : Fin 8) : Decidable (marked r) := by
  unfold marked
  infer_instance

/-- A marked prime alone cannot supply the residual scalar charge 7. -/
theorem one_site :
    ∀ (r : Fin 8) (odd : Bool), marked r → charge r odd ≠ 7 := by
  decide

/-- If two sites carry scalar residue 7 in each orientation, and a
marked site is present, their orientation parities must agree
separately. These sites cannot be shared-odd. -/
theorem two_site :
    ∀ (r s : Fin 8) (a b c d : Bool),
    marked r → relevant s →
    charge r a * charge s b = 7 → charge r c * charge s d = 7 →
    a = c ∧ b = d := by
  decide

/-- The two ways two sites can carry residual scalar charge 7. -/
theorem two_site_classification :
    ∀ (r s : Fin 8) (a b : Bool), marked r → relevant s →
    charge r a * charge s b = 7 →
    (s = 7 ∧ a = false ∧ b = true) ∨
    (marked s ∧ r ≠ s ∧ a = true ∧ b = true) := by
  decide

end Yamamura.Research.TwoOrientationBudget
