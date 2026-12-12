import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Yamamura.Research.PositiveFibreGramCut

theorem partialFraction {K : Type*} [Field K] (x d : K)
    (hx : x ≠ 0) (hd : d ≠ 0) (hxd : x+d ≠ 0) :
    1/(x*(x+d)) = (1/x-1/(x+d))/d := by
  field_simp
  ring

theorem foldCoefficient {K : Type*} [Field K] (s k : K)
    (hs : s ≠ 0) (hk : k ≠ 0) (hsk : s-k ≠ 0) :
    1/(s*k)+1/(s*(s-k)) = 1/(k*(s-k)) := by
  field_simp
  ring


open scoped BigOperators

def harmonic (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, 1 / ((j : ℚ)+1)

/-- The exact scalar lag correlation before multiplication by the common denominator. -/
theorem harmonicLag (m d : ℕ) (hd : 0 < d) :
    (d : ℚ) * (1 / (d : ℚ) +
      ∑ j ∈ Finset.range m, 1 / (((j : ℚ)+1)*((j : ℚ)+1+d))) =
      1 + harmonic m + harmonic d - harmonic (d+m) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hadd := Finset.sum_range_add (fun j => 1 / ((j : ℚ)+1)) d m
  calc
    _ = (1 : ℚ) + ∑ j ∈ Finset.range m,
        (d : ℚ) * (1 / (((j : ℚ)+1)*((j : ℚ)+1+d))) := by
      rw [mul_add, Finset.mul_sum]
      have hc : (d : ℚ) * (1 / (d : ℚ)) = 1 := by field_simp
      rw [hc]
    _ = (1 : ℚ) + ∑ j ∈ Finset.range m,
        (1 / ((j : ℚ)+1) - 1 / (((d+j : ℕ) : ℚ)+1)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjq : (j : ℚ)+1 ≠ 0 := by positivity
      have hsum : (j : ℚ)+1+d ≠ 0 := by positivity
      push_cast
      rw [show (d : ℚ) + (j : ℚ)+1 = (j : ℚ)+1+d by ring]
      field_simp
      ring
    _ = _ := by
      unfold harmonic
      rw [Finset.sum_sub_distrib]
      linarith

theorem secondMoment149 : (149-7)*75 % 149 = 71 := by decide

end Yamamura.Research.PositiveFibreGramCut
