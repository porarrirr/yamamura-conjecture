module

public import Mathlib

/-! Elementary pairing identities for the alternating invariant-factor candidate.
The finite abelian group and local/global bridges are not formalized here. -/

namespace Yamamura.Research.AlternatingSmithLayers

private def actual : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (b, r) :: xs => (b * r) * b * actual xs

private def representative : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, r) :: xs => r * representative xs

private def evenProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (b, _) :: xs => b * evenProduct xs

theorem pairing (xs : List (ℕ × ℕ)) :
    actual xs = representative xs * (evenProduct xs)^2 := by
  induction xs with
  | nil => simp [actual, representative, evenProduct]
  | cons a xs ih =>
    rcases a with ⟨b, r⟩
    simp only [actual, representative, evenProduct, ih]
    ring

theorem layerPair (a b j : ℕ) (h : b ≤ a) :
    (((if j ≤ a then 1 else 0) + (if j ≤ b then 1 else 0)) : ℕ) % 2 =
      (if b < j ∧ j ≤ a then 1 else 0) := by
  by_cases ha : j ≤ a <;> by_cases hb : j ≤ b <;>
    simp [ha, hb] <;> omega

end Yamamura.Research.AlternatingSmithLayers
