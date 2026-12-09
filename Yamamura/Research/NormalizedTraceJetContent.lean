import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Yamamura.Research.NormalizedTraceJetContent

theorem recover_reciprocals {R : Type*} [CommRing R] (a b : R) :
    (a + b - (b - a), a + b + (b - a)) = (2 * a, 2 * b) := by
  congr 1 <;> ring

theorem remove_pair (a b : ℕ) :
    (min a b + (a-b), min a b + (b-a)) = (a,b) := by
  simp only [Prod.mk.injEq]
  omega

theorem same_diagonal (c a b : ℕ) :
    min (c+a) (c+b) = c + min a b := by omega

end Yamamura.Research.NormalizedTraceJetContent
