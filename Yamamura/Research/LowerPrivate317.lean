module

public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.LowerPrivate317

theorem prime_and_band :
    Nat.Prime 317 ∧ Nat.Prime 79 ∧
    6241 = 79^2 ∧ 6241 / 317 = 19 ∧
    317 = 4*79+1 ∧ 317^2 = 100489 := by
  norm_num

theorem lifted_digit_fields :
    (4973:ℕ)%317=218 ∧ (93832:ℕ)=317*296 ∧
    0<296 ∧ 296<317 := by
  decide +kernel

end Yamamura.Research.LowerPrivate317
