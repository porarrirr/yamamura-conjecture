import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Yamamura.Research.ImaginaryQuadraticRatio

def cross {R : Type*} [CommRing R] : List (R × R) → R
  | [] => 0
  | b :: bs => b.1 * (bs.map Prod.fst).sum + cross bs

/-- Precision-eight product expansion, with the actual cross terms retained. -/
theorem product_mod_eight {R : Type*} [CommRing R] (h8 : (8 : R) = 0)
    (bs : List (R × R)) :
    (bs.map (fun b => 1 + 2*b.1 + 4*b.2)).prod =
    1 + 2*(bs.map Prod.fst).sum + 4*((bs.map Prod.snd).sum + cross bs) := by
  induction bs with
  | nil => simp [cross]
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, cross, ih]
    let H := (bs.map Prod.fst).sum
    let U := (bs.map Prod.snd).sum
    let V := cross bs
    change (1 + 2*b.1 + 4*b.2) * (1 + 2*H + 4*(U+V)) =
      1 + 2*(b.1+H) + 4*(b.2+U+(b.1*H+V))
    calc
      _ = 1 + 2*(b.1+H) + 4*(b.2+U+(b.1*H+V)) +
          (8 : R) * (b.1*(U+V) + b.2*H + 2*b.2*(U+V)) := by ring
      _ = _ := by rw [h8, zero_mul, add_zero]

/-- The upper cross coefficient comes from sum=0 and a squared sum=-2q. -/
theorem upper_cross_value {R : Type*} [CommRing R] (Q C : R)
    (h2 : (2 : R) ≠ 0) [IsDomain R] (h : -2*Q + 2*C = 0) : C = Q := by
  apply mul_left_cancel₀ h2
  linear_combination h

/-- The two Gaussian periods have sum -1. The exceptional harmonic
term at the third exponent decides which residue is obtained. -/
theorem lower_agree (eta : ZMod 8) :
    1 + 2*((-1-eta)-eta) + 4*((-1-eta)-1) = 7 := by
  ring_nf
  rw [show (8 : ZMod 8) = 0 by decide, mul_zero, sub_zero]
  decide

theorem lower_disagree (eta : ZMod 8) :
    1 + 2*((-1-eta)-eta) + 4*(eta-1) = 3 := by
  ring_nf
  decide

/-- Odd relative degree reduces the upper normalized norm to the same 5. -/
theorem odd_upper_factor (c : ZMod 8) : 1 + 4*(2*c+1) = 5 := by
  ring_nf
  simp [show (8 : ZMod 8) = 0 by decide]

theorem signed_agree : -(5 * 7 : ZMod 8) = 5 := by decide
theorem signed_disagree : -(5 * 3 : ZMod 8) = 1 := by decide

/-- An equal pair of split parities is invisible to the rational norm. -/
theorem norm_parity_split (a b : ZMod 2) : a + b = 0 ↔ a = b := by decide +revert

set_option maxRecDepth 12000 in
/-- The two recorded local units at 2011 have opposite square signs.
The inert dyadic-unit and ramified-uniformizer characters also differ. -/
theorem actual_2011_euler_tests :
    ((1433 : ZMod 2011)^1005 = 1) ∧ ((560 : ZMod 2011)^1005 = -1) ∧
    ((2 : ZMod 2011)^1005 = -1) ∧ ((503 : ZMod 2011)^1005 = 1) ∧
    ((6 : ZMod 11)^5 = -1) := by decide

theorem signed_content_char (s : ℤ) (h : s*s=1) : s*(-s) = -1 := by
  linear_combination -h

end Yamamura.Research.ImaginaryQuadraticRatio
