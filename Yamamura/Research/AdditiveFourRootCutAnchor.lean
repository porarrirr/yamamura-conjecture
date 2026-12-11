module

public import Yamamura.Research.AdditiveFourRootCut
public import Mathlib.Tactic.Primality.Lucas

@[expose] public section

namespace Yamamura.Research.AdditiveFourRootCut.Anchor

open Mathlib.Tactic.Primality

def quotientCandidates : List (ℕ × ℕ) :=
  [(7,1),(11,2),(31,5),(41,5),(71,8),(79,8),(181,13),(251,15),
   (6761,82),(55126494767,234790)]

/-- Floor roots of the explicit resultant-prime candidates, plus the
unique nontrivial odd square survivor n=25. -/
theorem gap_six_square_filter :
    quotientCandidates.all (fun pq ↦ decide
      (pq.2^2 ≤ pq.1-6 ∧ pq.1-6 < (pq.2+1)^2)) = true ∧
    (quotientCandidates.filter (fun pq ↦ 1 < pq.1-6 ∧ pq.1-6=pq.2^2)).map Prod.fst
      = [31] := by
  decide +kernel

def roots31 : List ℕ := [1,2,4,8,16]

def unorderedSum31 : List ℕ :=
  roots31.flatMap fun a ↦ (roots31.filter (fun b ↦ a ≤ b)).map (fun b ↦ (a+b)%31)

/-- The five small-order roots at the surviving prime form a Sidon
set even with repeated pairs allowed. The order jump to 25 is five. -/
theorem order_and_pair_sums :
    (roots31.all fun x ↦ powMod x 5 31 == 1) = true ∧
    powMod 31 5 25 = 1 ∧ 31%25 ≠ 1 ∧
    unorderedSum31.length=15 ∧ unorderedSum31.Nodup := by
  decide +kernel

/-- The positive proper relation at the nonsquare n=15 is in an
irreducible quadratic algebra with c²−2c+7=0 over F_19. -/
def mul19 (x y : ℕ × ℕ) : ℕ × ℕ :=
    ((x.1*y.1+12*x.2*y.2)%19, (x.1*y.2+x.2*y.1+2*x.2*y.2)%19)

def pow19 (x : ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  (List.range n).foldl (fun a _ ↦ mul19 a x) (1,0)

theorem positive_quadratic_control :
    ((List.range 19).all fun x ↦ (x^2)%19 != 14) = true ∧
    pow19 (0,1) 15=(1,0) ∧ pow19 (2,18) 15=(1,0) := by
  decide +kernel

/-- Signed chord failure on the two actual residues documented in #471.
Only the finite residue arithmetic is asserted here. -/
theorem signed_chord_nonmember :
    (67915693 + 1 - 30971853) % 67915693 =
      ((67915693 + 1 - 41678604) * 33229713) % 67915693 ∧
    powMod 33229713 (7137^2) 67915693=21096478 ∧
    21096478≠(1:ℕ) ∧ 21096478≠(67915692:ℕ) := by
  decide +kernel

end Yamamura.Research.AdditiveFourRootCut.Anchor
