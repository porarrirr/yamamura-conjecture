import Mathlib

/-! Candidate elementary core of the Farey valuation isolation.
No cyclotomic or ideal-norm bridge is claimed here. -/

namespace Yamamura.Research.PrimeSquareFareyParity

theorem left_region (k s r b a d c x y : ℕ)
    (h : b + d = k * s)
    (h₁ : b * x ≤ a * y) (h₂ : d * x ≤ c * y)
    (h₃ : s * x ≤ r * y) :
    k * min (s * x) (r * y) =
      min (b * x) (a * y) + min (d * x) (c * y) := by
  rw [min_eq_left h₃, min_eq_left h₁, min_eq_left h₂]
  calc
    k * (s * x) = (k * s) * x := by ring
    _ = (b + d) * x := by rw [h]
    _ = b * x + d * x := by ring

theorem right_region (k s r b a d c x y : ℕ)
    (h : a + c = k * r)
    (h₁ : a * y ≤ b * x) (h₂ : c * y ≤ d * x)
    (h₃ : r * y ≤ s * x) :
    k * min (s * x) (r * y) =
      min (b * x) (a * y) + min (d * x) (c * y) := by
  rw [min_eq_right h₃, min_eq_right h₁, min_eq_right h₂]
  calc
    k * (r * y) = (k * r) * y := by ring
    _ = (a + c) * y := by rw [h]
    _ = a * y + c * y := by ring

theorem center_region (k s r b a d c t : ℕ)
    (h : b + d = k * s)
    (h₁ : b * r = a * s + 1) (h₂ : c * s = d * r + 1) :
    k * min (s * (r * t)) (r * (s * t)) =
      min (b * (r * t)) (a * (s * t)) +
      min (d * (r * t)) (c * (s * t)) + t := by
  have hs : s * (r * t) = r * (s * t) := by ring
  have ha : a * (s * t) ≤ b * (r * t) := by
    calc
      a * (s * t) = (a * s) * t := by ring
      _ ≤ (a * s + 1) * t := Nat.mul_le_mul_right t (by omega)
      _ = b * (r * t) := by rw [← h₁]; ring
  have hc : d * (r * t) ≤ c * (s * t) := by
    calc
      d * (r * t) = (d * r) * t := by ring
      _ ≤ (d * r + 1) * t := Nat.mul_le_mul_right t (by omega)
      _ = c * (s * t) := by rw [← h₂]; ring
  rw [min_eq_left (le_of_eq hs), min_eq_right ha, min_eq_left hc]
  calc
    k * (s * (r * t)) = ((b + d) * r) * t := by rw [h]; ring
    _ = (a * s + 1 + d * r) * t := by rw [Nat.add_mul, h₁]
    _ = a * (s * t) + d * (r * t) + t := by ring


/-- Exact hard prime-square dimensions of the actual q=5 and q=7 controls. -/
theorem actual_hard_dimensions :
    5 ^ 2 = 25 ∧ 3 * 2 ^ 3 ≤ 25 ∧ 25 < 7 * 2 ^ 2 ∧
    7 ^ 2 = 49 ∧ 3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 := by
  exact ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    3603057 + 200 + 2 + 3 = 3603262 := by
  rfl

end Yamamura.Research.PrimeSquareFareyParity
