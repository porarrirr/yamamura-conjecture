module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

open scoped BigOperators

namespace Yamamura.Research.ImaginaryDyadicCut

/-- Multiplying one more conjugate transfers the first two elementary
symmetrics and the first trace of the 4-term. -/
theorem norm8_step (a e b c d : ZMod 8) :
    (1 + 2*a + 4*b + 4*c) * (1 + 2*d + 4*e) =
      1 + 2*(a+d) + 4*(b+d*a) + 4*(c+e) := by
  have h8 : (8 : ZMod 8) = 0 := by decide
  calc
    _ = 1 + 2*(a+d) + 4*(b+d*a) + 4*(c+e) +
      8*(a*e+b*d+c*d+2*b*e+2*c*e) := by ring
    _ = _ := by rw [h8, zero_mul, add_zero]

def sym2 : List (ZMod 8) → ZMod 8
  | [] => 0
  | x::xs => sym2 xs + x*xs.sum

/-- The exact truncated norm in the relative dyadic algebra. -/
theorem norm8_list (l : List (ZMod 8 × ZMod 8)) :
    (l.map (fun z => 1 + 2*z.1 + 4*z.2)).prod =
      1 + 2*(l.map Prod.fst).sum + 4*sym2 (l.map Prod.fst) + 4*(l.map Prod.snd).sum := by
  induction l with
  | nil => simp [sym2]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, sym2, ih]
    rw [mul_comm, norm8_step]
    ring

/-- Newton trace identity; use over the 2-adic integers before dividing by two. -/
theorem newton_step (r t e x : ℤ) (h : r^2 = t+2*e) :
    (r+x)^2 = (t+x^2)+2*(e+x*r) := by
  calc
    (r+x)^2 = r^2 + x^2 + 2*x*r := by ring
    _ = _ := by rw [h]; ring

def word (trace second extra : ZMod 8) := 1 + 2*trace + 4*second + 4*extra

/-- Raw lower word, the upper word, and their product for the two signs. -/
theorem pure_words :
    word (-1) 0 0 = 7 ∧ word (-1) 0 1 = 3 ∧
      word 0 1 0 = 5 ∧ (7:ZMod 8)*5 = 3 ∧ (3:ZMod 8)*5 = 7 := by decide

/-- The 3 and 3² conductors give a paired word, even when separately
the words differ at the two dyadic places. -/
theorem mixed3_pair (u v : ZMod 8) :
    (3 + 4*(u+1))*(1+4*v) = 3+4*(u+v+1) := by
  have h8 : (8 : ZMod 8) = 0 := by decide
  calc
    _ = 3 + 4*(u+v+1) + 8*(v + 2*(u+1)*v) := by ring
    _ = _ := by rw [h8, zero_mul, add_zero]

/-- The CRT-oriented periods at the 3 and 9 slots are opposite. -/
theorem mixed3_opposite (u v : ZMod 8) (h : u+v = -1) :
    (3 + 4*(u+1))*(1+4*v) = 3 := by
  rw [mixed3_pair, h, neg_add_cancel, mul_zero, add_zero]

/-- All odd squares equal 1 modulo 8; multiplying by the unit ±1 leaves
just the two residues 1 and 7. -/
theorem odd_square_word (a : ZMod 8) (ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) :
    a*a = 1 := by
  rcases ha with h|h|h|h <;> rw [h] <;> decide

theorem required_content (g u : ZMod 8) (hu : u=1 ∨ u=7) (h : g*u=3) :
    g=3 ∨ g=5 := by
  rcases hu with hu|hu
  · left
    simpa [hu] using h
  · right
    calc
      g = g*u*7 := by rw [mul_assoc,hu, show (7:ZMod 8)*7=1 by decide, mul_one]
      _ = 5 := by rw [h]; decide

end Yamamura.Research.ImaginaryDyadicCut
