import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.CyclicHalfturnAntitrace

theorem quarticRotation {R : Type*} [CommRing R] (a b c d : R) :
    (b-d)*(c-a) = -((a-c)*(b-d)) := by ring

theorem quarticRationalRotation {R : Type*} [CommRing R] (t a b c d : R) :
    (-t)*(b-d)*(c-a) = t*(a-c)*(b-d) := by ring

theorem evenPairedValuation (k r : ℕ) :
    ((4*k/2)*r)%2=0 := by
  have h : 4*k/2 = 2*k := by omega
  rw [h, Nat.mul_assoc, Nat.mul_mod]
  simp

theorem orderTwoResidue (e r c : ZMod 2) :
    (2*e)*c + r*e = r*e := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_mul, zero_mul, zero_add]

/-- Two degree-two units in the actual 5^378 example, in
F_19[z]/(z²-4z+1). -/
theorem actual19 :
    ((13*13+4*13*10+10*10)*(9*9) : ℕ)%19=12 ∧
    (9*16 : ℕ)%19=11 ∧ (12^9 : ℕ)%19=18 := by decide

theorem cDifference19 {R : Type*} [CommRing R] (z : R)
    (hz : z*z=4*z-1) :
    (z-2)*(2-z)=-3 := by
  calc
    _ = -(z*z) + 4*z - 4 := by ring
    _ = _ := by rw [hz]; ring

end Yamamura.Research.CyclicHalfturnAntitrace
