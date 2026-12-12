module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.ManyFullOddBandTwo

/-- The only nonzero Band-2 stationary root is -2. -/
theorem band_two_root {F : Type*} [Field F]
    (h2 : (2:F)≠0) (x : F) (hx : x≠0) :
    x+x^2/2=0 ↔ x=-2 := by
  have h : (2:F)*(x+x^2/2)=x*(x+2) := by
    field_simp
    ring
  constructor
  · intro hz
    rw [hz,mul_zero] at h
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h.symm).resolve_left hx)
  · intro hz
    rw [hz]
    field_simp
    ring

theorem fixture_primes : Nat.Prime 76091 ∧ Nat.Prime 76099 ∧ Nat.Prime 76123
    ∧ Nat.Prime 76147 ∧ Nat.Prime 76163 := by norm_num

theorem fixture_lifts :
    Nat.powMod 76089 76091 (76091*76091)=3711718978 ∧
    Nat.powMod 76097 76099 (76099*76099)=263150340 ∧
    Nat.powMod 76121 76123 (76123*76123)=1553365936 ∧
    Nat.powMod 76145 76147 (76147*76147)=2249839260 ∧
    Nat.powMod 76161 76163 (76163*76163)=4103205460 := by decide +kernel

end Yamamura.Research.ManyFullOddBandTwo
