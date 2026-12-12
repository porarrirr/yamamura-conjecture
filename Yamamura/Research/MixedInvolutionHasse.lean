module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.MixedInvolutionHasse

/-- The quadratic norm of 1-y, where y has split component a and
anti-invariant component b, is a unit square times a trace difference. -/
theorem mixed_norm_identity {R : Type*} [CommRing R]
    (a ai b bi : R) (ha : a*ai=1) (hb : b*bi=1) :
    (1-a*b)*(1-a*bi)=a*((a+ai)-(b+bi)) := by
  calc
    _ = 1-a*(b+bi)+a*a*(b*bi) := by ring
    _ = a*((a+ai)-(b+bi)) := by
      rw [hb, mul_one]
      symm
      calc
        _ = a*a+a*ai-a*(b+bi) := by ring
        _ = _ := by rw [ha]; ring

def anchor : ℕ := 15532131605^2
def period : ℕ := 227985784010710
def mult : ℕ := 8663459792406981
def returned : ℕ := anchor*mult^2

theorem primes : Nat.Prime 59 ∧ Nat.Prime 47 := by norm_num

theorem exact_return :
    (returned = 18106931211636976747824965246223957254907653617595025) ∧
    mult % period = 1 ∧ returned/59^28=472 ∧ returned/47^31=2 ∧
    6*2^173<4*returned ∧ 4*returned<7*2^173 := by decide +kernel

/-- Two-dimensional residue calculations for the mixed trace and the
singular unit; the angle replay is independently exact integer arithmetic. -/
theorem exact_markers :
    (47-33:ℕ)=14 ∧ 28*14%59=38 ∧
    Nat.powMod 14 29 59=58 ∧ Nat.powMod 38 29 59=58 ∧
    (332*10)%59=16 ∧ (332*10*38)%59=18 ∧
    Nat.powMod 16 29 59=1 ∧ Nat.powMod 18 29 59=58 ∧
    Nat.powMod 46 29 59=1 ∧ Nat.powMod 33 23 47=46 := by decide +kernel

end Yamamura.Research.MixedInvolutionHasse
