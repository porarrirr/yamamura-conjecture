module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

public section

namespace Yamamura.Research.RamifiedNineteenBandSix

def H : List ℕ := [0,1,10,13,5,4,16]
def A : List ℕ := [1,15,1]
def B : List ℕ := [6,8,9,1]

/-- Coefficients of H_6 = 16 X (X²+15X+1)(X³+9X²+8X+6) mod 19. -/
theorem band_six_factor_coefficients :
    ∀ k : Fin 7, H[k.val]! =
      (List.range 3 |>.foldl (fun z i =>
        z + if i+1 ≤ k.val then 16*A[i]!*B[k.val-i-1]! else 0) 0) % 19 := by
  decide

def first : ℕ := 103288318225
def second : ℕ := 103655022025

/-- The two examples have the same first two digits and wild exponent,
but opposite angular squareclasses. -/
theorem strict_examples :
    first = (19*16915)^2 ∧ second = (19*16945)^2 ∧
    6*2^36 ≤ 4*first ∧ 4*first < 7*2^36 ∧
    6*2^36 ≤ 4*second ∧ 4*second < 7*2^36 ∧
    first/19^7=115 ∧ second/19^7=115 ∧
    16915^2%6858=1465 ∧ 16945^2%6858=2281 ∧
    (9*4*13)%19=12 ∧ (9*15*13)%19=7 ∧
    (¬ ∃ x : Fin 19, x.val^2%19=12) ∧
    (∃ x : Fin 19, x.val^2%19=7) := by
  decide

end Yamamura.Research.RamifiedNineteenBandSix
