module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Lean.Elab.Tactic.Omega

public section

namespace Yamamura.Research.HarmonicIntervalSpacing

open Polynomial

theorem extra_layer_capacity {K : Type*} [Field K] {M C : K[X]}
    (hC : C ≠ 0) (a : ℕ) (h : M ^ (a + 1) ∣ C) :
    (a + 1) * M.natDegree ≤ C.natDegree := by
  simpa [natDegree_pow, Nat.mul_comm] using natDegree_le_of_dvd h hC

/-- Sharp minimum of the relaxed two-block inequalities at odd length.
No torsion restriction is used in this arithmetic implication. -/
theorem odd_gap (h q r f : ℕ) (hr : r < 2*h+1) (hf : 0 < f)
    (hs : (2*h+1-r)*f ≤ q-1) (hl : r*f ≤ q) :
    (2*h+1)*((h+1)*f)+(h+1) ≤ (2*h+1)*q+r := by
  have hq : 0 < q := by
    have hpos := Nat.mul_pos (show 0 < 2*h+1-r by omega) hf
    omega
  by_cases hh : h+1 ≤ r
  · have hc : (h+1)*f ≤ q :=
      (Nat.mul_le_mul_right f hh).trans hl
    exact Nat.add_le_add (Nat.mul_le_mul_left (2*h+1) hc) hh
  · have hi : h+1 ≤ 2*h+1-r := by omega
    have hc : (h+1)*f ≤ q-1 :=
      (Nat.mul_le_mul_right f hi).trans hs
    have hc' : (h+1)*f+1 ≤ q := by omega
    have hp := Nat.mul_le_mul_left (2*h+1) hc'
    rw [Nat.mul_add, Nat.mul_one] at hp
    omega

/-- If the available width is less than twice the gap, at most two ordered
points can occur. -/
theorem no_three_in_short_window {a b c gap width : ℕ}
    (hab : a + gap ≤ b) (hbc : b + gap ≤ c)
    (hac : c ≤ a + width) (hw : width < 2*gap) : False := by omega

theorem actual_anchors :
    (7095^2 / 13^6 = 10 ∧ 3*2^25 ≤ 2*7095^2 ∧ 4*7095^2 < 7*2^25) ∧
    (459^2 / 23^3 = 17 ∧ 3*2^17 ≤ 2*459^2 ∧ 4*459^2 < 7*2^17) ∧
    (14835^2 / 47^4 = 45 ∧ 3*2^27 ≤ 2*14835^2 ∧ 4*14835^2 < 7*2^27) := by
  decide

end Yamamura.Research.HarmonicIntervalSpacing
