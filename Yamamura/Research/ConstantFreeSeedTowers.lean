import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! The degree-two product truncation used in the dyadic seed norm
calculation. The cyclotomic specialization is in the strategy note. -/
namespace Yamamura.Research.ConstantFreeSeedTowers

section
variable {R : Type*} [CommRing R]

def firstMoment (l : List (R × R)) : R := (l.map Prod.fst).sum

def secondMoment (l : List (R × R)) : R := (l.map Prod.snd).sum

def crossMoment : List (R × R) → R
  | [] => 0
  | (a, _) :: l => a * firstMoment l + crossMoment l

theorem truncated_prod (t : R) (ht : t ^ 3 = 0) (l : List (R × R)) :
    (l.map (fun z => 1 + t * z.1 + t ^ 2 * z.2)).prod =
      1 + t * firstMoment l + t ^ 2 * (secondMoment l + crossMoment l) := by
  induction l with
  | nil => simp [firstMoment, secondMoment, crossMoment]
  | cons z l ih =>
    rcases z with ⟨a, b⟩
    simp only [List.map_cons, List.prod_cons, ih]
    change (1 + t*a + t^2*b) *
      (1 + t * firstMoment l + t^2 * (secondMoment l + crossMoment l)) =
      1 + t * (a + firstMoment l) +
        t^2 * (b + secondMoment l + (a * firstMoment l + crossMoment l))
    linear_combination
      (a * (secondMoment l + crossMoment l) +
        b * firstMoment l +
        t * b * (secondMoment l + crossMoment l)) * ht

def squareMoment (l : List (R × R)) : R := (l.map (fun z => z.1 ^ 2)).sum

theorem moment_square (l : List (R × R)) :
    firstMoment l ^ 2 = squareMoment l + 2 * crossMoment l := by
  induction l with
  | nil => simp [firstMoment, squareMoment, crossMoment]
  | cons z l ih =>
    rcases z with ⟨a, b⟩
    change (a + firstMoment l)^2 =
      a^2 + squareMoment l + 2 * (a * firstMoment l + crossMoment l)
    linear_combination ih

end

theorem dyadic_prod (l : List (ZMod 8 × ZMod 8)) :
    (l.map (fun z => 1 + 2 * z.1 + 4 * z.2)).prod =
      1 + 2 * firstMoment l + 4 * (secondMoment l + crossMoment l) := by
  simpa [show (2 : ZMod 8) ^ 2 = 4 by decide] using
    truncated_prod (2 : ZMod 8) (by decide) l

theorem first_second_quartiles :
    (1 + 2 * (-1) + 4 * (-2 + 1) : ZMod 8) = 3 ∧
    (1 + 2 * (-1) + 4 * (-3 + 1) : ZMod 8) = 7 := by decide

theorem third_fourth_quartiles (k : ZMod 8) :
    1 + 2 * (-4) + 4 * (-3 + (16 - 3 * (2*k+1))) = 1 ∧
    1 + 2 * (-4) + 4 * (-4 + (16 - 3 * (2*k+1))) = 5 := by
  fin_cases k <;> decide

theorem residue_nonsquare (z : ZMod 8) (h : z = 3 ∨ z = 7 ∨ z = 5) :
    ¬ IsSquare z := by
  intro ⟨w, hw⟩
  rcases h with h | h | h <;> rw [h] at hw <;> fin_cases w <;> contradiction

end Yamamura.Research.ConstantFreeSeedTowers
