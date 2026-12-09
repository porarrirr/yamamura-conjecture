module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.UpperBandOrderInput

/-- Nonsingular factor/order rows at 11: exact power residues for the small
units in `ZMod 11`, the upper-band period input. -/
public theorem zmod11_order_rows :
    (2 : ZMod 11) ^ 10 = 1 ∧ (2 : ZMod 11) ^ 5 = 10 ∧
    (3 : ZMod 11) ^ 5 = 1 ∧ (5 : ZMod 11) ^ 5 = 1 ∧ (7 : ZMod 11) ^ 5 = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Two-quarter scale inequality: `[2·11^e, 10·11^e)` spans at least two full
dyadic quarters since `4·(2·11^e) ≤ 10·11^e`. -/
public theorem two_quarter_scale_cover (e : ℕ) :
    4 * (2 * 11 ^ e) ≤ 10 * 11 ^ e := by
  have h : 0 < 11 ^ e := pow_pos (show 0 < 11 from by norm_num) e
  omega

/-- Strict containment of the upper endpoint. -/
public theorem upper_scale_strict (e : ℕ) :
    2 * 11 ^ e < 10 * 11 ^ e := by
  have h : 0 < 11 ^ e := pow_pos (show 0 < 11 from by norm_num) e
  omega

end Yamamura.Research.UpperBandOrderInput
