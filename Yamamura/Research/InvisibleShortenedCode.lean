import Mathlib

/-! Elementary arithmetic fragments for invisible prime-support code shortening.
The actual cyclotomic support, finite-code, and height bridges are not formalized here.
Compilation not run in the author environment. -/
namespace Yamamura.Research.InvisibleShortenedCode

theorem witness_count_of_shortening (r k missing w cap : ℕ)
    (h : r ≤ k + missing + w) (hc : k ≤ cap) :
    r - (cap + missing) ≤ w := by
  omega

theorem residual_half_distance (d a b c : ℕ)
    (h₁ : d ≤ a + b) (h₂ : d ≤ c + b) (h₃ : a + c = d) :
    (d + 1) / 2 ≤ b := by
  omega

theorem strict_distance_example : (5 : ℕ) + (5 + 1) / 2 + (5 + 3) / 4 = 10 := by
  decide


/-- Exact control dimensions at `n=99`. -/
theorem control99_dimensions :
    8 ^ 2 = 64 ∧ 1 + 0 = 1 ∧ 1 - (0 + 0) ≤ 1 := by
  exact ⟨rfl, rfl, by decide⟩

/-- Exact hard-square `n=49` control dimensions. -/
theorem hard49_dimensions :
    49 = 7 ^ 2 ∧ 3 * 2 ^ 4 ≤ 49 ∧ 49 < 7 * 2 ^ 3 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    2000 + 7 + 2 = 2009 := by
  rfl

end Yamamura.Research.InvisibleShortenedCode
