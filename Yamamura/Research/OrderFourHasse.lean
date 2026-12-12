module

public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace Yamamura.Research.OrderFourHasse

theorem local_prime_pair : Nat.Prime 77479 ∧ Nat.Prime 97 := by norm_num

theorem order_product :
    (3*5*13*37*149*349*3001497721 : ℕ) = 1126123570770837015 := by decide

theorem quadratic_splitting_checks :
    Nat.powMod 77479 1 3=1 ∧ Nat.powMod 77479 2 5=1 ∧
    Nat.powMod 77479 6 13=1 ∧ Nat.powMod 77479 18 37=1 ∧
    Nat.powMod 77479 74 149=1 ∧ Nat.powMod 77479 174 349=1 ∧
    Nat.powMod 77479 1500748860 3001497721=1 := by decide +kernel

theorem angular_checks :
    (77338*33230:ℕ)%77479=40789 ∧
    Nat.powMod 40789 38739 77479=1 ∧
    Nat.powMod 6468 38739 77479=77478 ∧
    Nat.powMod 56 48 97=96 := by decide +kernel

end Yamamura.Research.OrderFourHasse
