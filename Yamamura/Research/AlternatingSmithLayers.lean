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
  by_cases hb : j ≤ b
  · have ha : j ≤ a := le_trans hb h
    simp [ha, hb, not_lt_of_ge hb]
  · by_cases ha : j ≤ a
    · have hbj : b < j := Nat.lt_of_not_ge hb
      simp [ha, hb, hbj]
    · simp [ha, hb, Nat.lt_of_not_ge hb]


/-- Exact hard-degree compression dimensions. -/
theorem hard_compression_dimensions :
    5 ^ 2 = 25 ∧
    3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 ∧
    0 < 4 := by
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    8000 + 4 + 5061 = 13065 := by
  rfl

end Yamamura.Research.AlternatingSmithLayers
