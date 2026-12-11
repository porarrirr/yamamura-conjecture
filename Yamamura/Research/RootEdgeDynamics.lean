module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.RootEdgeDynamics

/-- The root-edge exponent makes the increment follow the small power. -/
theorem increment_power {G : Type*} [Monoid G] (x : G) (s c : ℕ)
    (hx : x^(s*s)=1) : (x^s)^(s+c)=(x^s)^c := by
  rw [pow_add, ← pow_mul, hx, one_mul]

/-- Iterating the coupled Frobenius-power equations. -/
theorem power_iterate {G : Type*} [CommMonoid G] (x y : G) (p c : ℕ)
    (hx : x^p=x^c*y) (hy : y^p=y^c) (m : ℕ) :
    x^(p^(m+1))=x^(c^(m+1))*y^((m+1)*c^m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    have hpow : (y^((m+1)*c^m))^p = y^((m+1)*c^(m+1)) := by
      calc
        (y^((m+1)*c^m))^p = (y^p)^((m+1)*c^m) := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = _ := by
          rw [hy, ← pow_mul]
          congr 1
          rw [pow_succ]
          ring
    rw [pow_succ p (m+1), pow_mul, ih, mul_pow, ← pow_mul, mul_comm (c^(m+1)) p,
      pow_mul, hx, mul_pow, ← pow_mul, hpow, mul_assoc, ← pow_add]
    rw [show c*c^(m+1)=c^(m+1+1) by rw [pow_succ]; ring]
    rw [show c^(m+1)+(m+1)*c^(m+1)=(m+1+1)*c^(m+1) by ring]


/-- A signed return in the square-zero quotient bounds the conductor. -/
theorem signed_nilpotent_return {R : Type*} [CommRing R] (p c u : R) (m : ℕ)
    (hs : (p-c)^2=0) (hm : p^m=u) : (c^m-u)^2=0 := by
  obtain ⟨v,hv⟩ := sub_dvd_pow_sub_pow p c m
  have h : c^m-u=-(p-c)*v := by
    rw [hm] at hv
    linear_combination -hv
  rw [h, mul_pow, neg_pow, hs]
  norm_num

/-- Clearing the second Frobenius relation cancels the increment power. -/
theorem general_two_step {F : Type*} [Field F] (P Q : F → F)
    (x r y : F) (c : ℕ) (hy : y ≠ 0) (hr : r=x^c*y)
    (h : y^c*Q r+r^c*P r=0) : x^(c*c)*P r+Q r=0 := by
  have hr' : r^c=x^(c*c)*y^c := by rw [hr, mul_pow, ← pow_mul]
  rw [hr'] at h
  apply (mul_eq_zero.mp (show y^c*(x^(c*c)*P r+Q r)=0 by linear_combination h)).resolve_left
  exact pow_ne_zero _ hy

/-- The short harmonic polynomials for offset two. -/
def a3 {F : Type*} [CommRing F] (x : F) : F := 6+3*x+2*x^2
def b3 {F : Type*} [CommRing F] (x : F) : F := 2+3*x+6*x^2

/-- The second Frobenius relation becomes a fixed rational constraint. -/
theorem eliminate_increment {F : Type*} [Field F] (x r y : F)
    (hy : y ≠ 0) (hr : r=x^2*y)
    (h : y^2*b3 r+r^2*a3 r=0) : x^4*a3 r+b3 r=0 := by
  apply (mul_eq_zero.mp (show y^2*(x^4*a3 r+b3 r)=0 by
    rw [hr] at h ⊢
    linear_combination h)).resolve_left (pow_ne_zero _ hy)

def kernelVal {F : Type*} [CommRing F] (x : F) : F :=
  let u := -x^4*a3 x
  let v := b3 x
  x^4*(6*v^2+3*u*v+2*u^2)+(2*v^2+3*u*v+6*u^2)

/-- The dynamics constraint yields the explicit fixed polynomial. -/
theorem kernel_zero {F : Type*} [CommRing F] (x r : F)
    (hr : -x^4*a3 x=r*b3 x) (h : x^4*a3 r+b3 r=0) :
    kernelVal x=0 := by
  unfold kernelVal
  dsimp only
  rw [hr]
  simp only [a3, b3] at h ⊢
  linear_combination (2+3*x+6*x^2)^2*h

/-- The degree-sixteen polynomial is a degree-eight trace polynomial. -/
def traceVal {F : Type*} [CommRing F] (t : F) : F :=
  8*t^8+24*t^7+2*t^6-96*t^5-176*t^4-24*t^3+277*t^2+336*t+262

theorem trace_identity {F : Type*} [Field F] (x : F) (hx : x ≠ 0) :
    kernelVal x=x^8*traceVal (x+x⁻¹) := by
  unfold kernelVal traceVal a3 b3
  field_simp
  ring

/-- The apparent pole of the short ratio does not hide an odd-torsion pair. -/
theorem exceptional_common_denominator {F : Type*} [Field F] (x : F)
    (h4 : (4:F) ≠ 0) (hodd : x ≠ -1) (h1 : x ≠ 1)
    (ha : a3 x=0) (hb : b3 x=0) : False := by
  have hh : (4:F)*(1-x)*(1+x)=0 := by
    simp only [a3, b3] at ha hb
    linear_combination ha-hb
  rcases mul_eq_zero.mp hh with h | h
  · exact h1 (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h4)).symm
  · exact hodd (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h : x+1=0))

theorem candidate_primes :
    (5:ℕ).Prime ∧ (7:ℕ).Prime ∧ (11:ℕ).Prime ∧ (107:ℕ).Prime ∧ (613:ℕ).Prime := by
  norm_num

theorem exact_q3_controls :
    6*2^4≤4*5^2 ∧ 4*5^2<7*2^4 ∧
    6*2^9≤4*29^2 ∧ 4*29^2<7*2^9 ∧
    6*2^11≤4*59^2 ∧ 4*59^2<7*2^11 ∧
    6*2^14≤4*165^2 ∧ 4*165^2<7*2^14 ∧
    6*2^15≤4*227^2 ∧ 4*227^2<7*2^15 ∧
    6*2^17≤4*461^2 ∧ 4*461^2<7*2^17 := by decide +kernel

open Mathlib.Tactic.Primality

theorem full_unit_symbols :
    powMod 3 3 7=6 ∧ powMod 14 15 31=1 ∧ powMod 11 30 61=60 ∧
    powMod 55 83 167=166 ∧ powMod 200 114 229=228 ∧ powMod 8 231 463=1 := by
  decide +kernel

end Yamamura.Research.RootEdgeDynamics
