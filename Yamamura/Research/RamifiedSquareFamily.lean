module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Yamamura

/-- The residue `7` modulo `11` is a quadratic nonresidue. -/
theorem zmod11_seven_not_square : ¬ IsSquare (7 : ZMod 11) := by
  intro h
  rcases h with ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

/-- The exponent difference appearing in the odd-square family is even. -/
theorem eleven_pow_two_mul_sub_one_even (k : ℕ) : Even (11 ^ (2 * k) - 1) := by
  have hpos : 0 < 11 ^ (2 * k) := pow_pos (by norm_num) _
  have hodd : Odd (11 ^ (2 * k)) := Odd.pow (⟨5, by norm_num⟩ : Odd 11)
  obtain ⟨m, hm⟩ := hodd
  use m
  omega

/-- The base of the infinite square family is `4489`. -/
theorem sixtyseven_sq : 67 ^ 2 = 4489 := by norm_num

end Yamamura
