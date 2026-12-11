module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

public section

namespace Yamamura.Research.DeepRamificationInflation

/-- Derivative trichotomy from the Euler relation and the derivative of
the geometric sum. The letters are the corresponding field jets. -/
theorem jet_trichotomy {K : Type*} [Field K]
    (a h h' h'' l' l'' l''' g g' : K)
    (ha : a ≠ 0) (ha₁ : a - 1 ≠ 0) (hg' : g' ≠ 0)
    (e₁ : a*l' = h) (e₂ : a*l'' + l' = h')
    (e₃ : a*l''' + (2:K)*l'' = h'')
    (e₄ : (a-1)*h' = g) (e₅ : (a-1)*h'' + h' = g') :
    (h ≠ 0 → l' ≠ 0) ∧
    (h = 0 → g ≠ 0 → l' = 0 ∧ l'' ≠ 0) ∧
    (h = 0 → g = 0 → l' = 0 ∧ l'' = 0 ∧ l''' ≠ 0) := by
  have hz : h = 0 → l' = 0 := fun h0 =>
    (mul_eq_zero.mp (e₁.trans h0)).resolve_left ha
  refine ⟨?_, ?_, ?_⟩
  · intro hn l0
    apply hn
    simpa [l0] using e₁.symm
  · intro h0 gn
    have l0 := hz h0
    refine ⟨l0, fun l20 => gn ?_⟩
    have h10 : h' = 0 := by simpa [l0,l20] using e₂.symm
    simpa [h10] using e₄.symm
  · intro h0 g0
    have l0 := hz h0
    have h10 : h' = 0 := (mul_eq_zero.mp (e₄.trans g0)).resolve_left ha₁
    have l20 : l'' = 0 := by
      apply (mul_eq_zero.mp _).resolve_left ha
      simpa [l0,h10] using e₂
    refine ⟨l0,l20,fun l30 => hg' ?_⟩
    have h20 : h'' = 0 := by simpa [l20,l30] using e₃.symm
    simpa [h10,h20] using e₅.symm

theorem integer_threshold (d s : ℕ) : ¬ (d ≤ 2*s) ↔ 2*s+1 ≤ d := by omega

theorem packet_count (d k s : ℕ) (hs : 1 ≤ s) (hk : s ≤ k) :
    2*s+1 ≤ d ↔ s ≤ min k ((d-1)/2) := by omega

end Yamamura.Research.DeepRamificationInflation
