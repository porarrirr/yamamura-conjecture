module

public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Yamamura.Research.ExplicitUpper953

theorem degree_and_prime :
    953^2 = 908209 ∧ 9082091 = 10 * 908209 + 1 := by decide

theorem divided_digit_nonzero : 0 < 3292148 ∧ 3292148 < 9082091 := by decide

theorem prime_witness : Nat.Prime 9082091 := by norm_num

end Yamamura.Research.ExplicitUpper953
