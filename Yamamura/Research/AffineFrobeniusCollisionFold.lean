import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.AffineFrobeniusCollisionFold

def membership (s : Fin 128) (a : Fin 8) : Bool :=
  decide (a.val ≠ 0) && s.val.testBit (a.val - 1)

def add3 (a b : Fin 8) : Fin 8 :=
  Fin.ofNat 8 (a.val ^^^ b.val)

def tripleFree (s : Fin 128) : Bool :=
  (List.finRange 8).all fun a =>
    (List.finRange 8).all fun b =>
      !(membership s a && membership s b && membership s (add3 a b))

def parityDot (a b : Fin 8) : Bool :=
  let z := a.val &&& b.val
  (z.testBit 0 ^^ z.testBit 1) ^^ z.testBit 2

def hasAffineCharacter (s : Fin 128) : Bool :=
  (List.finRange 8).any fun a =>
    (List.finRange 8).all fun b => !membership s b || parityDot a b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
/-- In the three-bit CRT cube, a triple is the only obstruction to an
affine character taking value 1 on all the selected nonzero patterns. -/
theorem rank_three_affine_character :
    (List.finRange 128).all (fun s => tripleFree s == hasAffineCharacter s) = true := by
  decide

/-- Determinant of multiplication by a+b*u+c*u^2 in the real
order-seven trace coordinates 1,u,u^2, with u^3=1+2u-u^2. -/
def realSevenNorm (a b c : ℤ) : ℤ :=
  a*((a+2*c)*(a-b+3*c)-(2*b-c)*(b-c)) -
  c*(b*(a-b+3*c)-(2*b-c)*c) +
  (b-c)*(b*(b-c)-(a+2*c)*c)

theorem real_seven_norm_anchor : realSevenNorm 37 50 26 = 87121 := by
  decide

theorem real_seven_norm_441 : realSevenNorm (-17) (-18) 4 = 7741 := by
  decide

/-- Multiplication by the fixed coordinate extracts the mixed trace difference. -/
theorem mixed_trace_factor {R : Type*} [CommRing R]
    (a ai b bi : R) (ha : a*ai=1) (hb : b*bi=1) :
    (1-a*b)*(1-a*bi) = a*((a+ai)-(b+bi)) := by
  have h0 : (1-a*b)*(1-a*bi) - a*((a+ai)-(b+bi)) =
      a^2*(b*bi-1) - (a*ai-1) := by ring
  rw [ha, hb] at h0
  have h1 : (1-a*b)*(1-a*bi) - a*((a+ai)-(b+bi)) = 0 := by
    simpa using h0
  exact sub_eq_zero.mp h1

end Yamamura.Research.AffineFrobeniusCollisionFold
