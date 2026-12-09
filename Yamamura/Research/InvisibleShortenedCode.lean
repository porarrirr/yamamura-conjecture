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

end Yamamura.Research.InvisibleShortenedCode
