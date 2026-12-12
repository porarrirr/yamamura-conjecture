import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace Yamamura.Research.AboveDegreeOddSignDeficits


private theorem invertSmallResidue (a r : ℕ) (ha : a=3 ∨ a=5)
    (hr : r<8) (h : (a*r)%8=1) : r=a := by
  rcases ha with h3 | h5
  · subst a
    interval_cases r <;> norm_num at *
  · subst a
    interval_cases r <;> norm_num at *

theorem positiveResidual157 (k : ℕ) (h : (23066441*237266251*k)%8=1) :
    k%8=3 := by
  have t := Nat.mul_mod (23066441*237266251) k 8
  have hc : (23066441*237266251)%8=3 := by decide
  rw [h,hc] at t
  exact invertSmallResidue 3 (k%8) (Or.inl rfl) (Nat.mod_lt _ (by decide)) t.symm

theorem positiveResidual167 (k : ℕ) (h : (278891*4120559*k)%8=1) :
    k%8=5 := by
  have t := Nat.mul_mod (278891*4120559) k 8
  have hc : (278891*4120559)%8=5 := by decide
  rw [h,hc] at t
  exact invertSmallResidue 5 (k%8) (Or.inr rfl) (Nat.mod_lt _ (by decide)) t.symm

theorem dyadicTraceDigit (n : ℕ) (hn : n%2=1) :
    (45-12*(n%2))%8 = 1 := by norm_num [hn]

theorem witnessDigits :
    332951320093127=23066441*14434447 ∧
    12474666059236656=237266251*52576656 ∧
    3625803480870=4120559*879930 ∧
    12748386501=278891*45711 := by decide

end Yamamura.Research.AboveDegreeOddSignDeficits
