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

theorem paired_energy_derivative {R : Type*} [CommRing R]
    (m l p p' d d' y q : R)
    (h₁ : p' = m * d)
    (h₂ : (y ^ 2 - 4) * d' + y * d - m * p = -(2 * l * q)) :
    2 * p * p' - 2 * y * d ^ 2 - 2 * (y ^ 2 - 4) * d * d' =
      4 * l * d * q := by
  rw [h₁]
  calc
    _ = -(2 * d) * ((y ^ 2 - 4) * d' + y * d - m * p) := by ring
    _ = _ := by rw [h₂]; ring

end Yamamura.Research.NormalizedTraceJetContent
