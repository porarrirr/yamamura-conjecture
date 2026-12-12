module

public import Mathlib.Algebra.Field.Basic

@[expose] public section

namespace Yamamura.Research.CubicPacketSwitch

def oddSum (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

def twoTrue (a b c : Bool) : Prop :=
  (a = true ∧ b = true ∧ c = false) ∨
  (a = true ∧ b = false ∧ c = true) ∨
  (a = false ∧ b = true ∧ c = true)

/-- One-hot periods give a nonconstant two-one bit profile even after taking the
ratio of consecutive conjugates. -/
theorem two_true_switched_profile (a b c : Bool)
    (h : oddSum a b c = true)
    (hp : oddSum (a && b) (b && c) (c && a) = false) :
    twoTrue
      (Bool.xor (Bool.xor a b) (Bool.xor b c))
      (Bool.xor (Bool.xor b c) (Bool.xor c a))
      (Bool.xor (Bool.xor c a) (Bool.xor a b)) := by
  cases a <;> cases b <;> cases c <;> simp_all [oddSum, twoTrue]

/-- Switching changes a local marked bit whenever their difference is nonzero. -/
theorem mark_one_lift_of_marked_ratio (a b : Bool) (h : Bool.xor a b = true) :
    (a = true ∧ b = false) ∨ (a = false ∧ b = true) := by
  cases a <;> cases b <;> simp_all

/-- A marked even valuation vector is necessarily supported on two branches. -/
theorem two_true_even_nonconstant (a b c : Bool)
    (h : oddSum a b c = false) (hn : ¬ (a = b ∧ b = c)) :
    twoTrue a b c := by
  cases a <;> cases b <;> cases c <;> simp_all [oddSum, twoTrue]

/-- All other conductor factors cancel in the ratio of two orientations. -/
theorem packet_ratio {K : Type*} [Field K] (a b r : K) (hr : r ≠ 0) :
    (b*r)/(a*r) = b/a := by
  simpa using (mul_div_mul_right b a hr)

/-- Rotation of a single cubic packet does not change its rational norm. -/
theorem rotated_packet_norm {K : Type*} [CommMonoid K] (a b c r : K) :
    r * ((a*b)*c) = r * ((b*c)*a) := by
  rw [mul_assoc a b c, mul_comm a (b*c)]

end Yamamura.Research.CubicPacketSwitch
