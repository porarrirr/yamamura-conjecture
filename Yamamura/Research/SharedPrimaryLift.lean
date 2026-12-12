module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

namespace Yamamura.SharedPrimaryLift

/-- A modular norm suffices for the gcd, including all prime-power depths
visible at the given precision. -/
public theorem gcd_mod_preserved (m w : ℕ) :
    Nat.gcd m (w % m) = Nat.gcd m w := by
  rw [Nat.gcd_comm m (w % m), ← Nat.gcd_rec]

/-- The visible exponent at a prime after taking the modular gcd is the
minimum of the true exponent and the carrier precision. -/
public theorem visibility {m w p : ℕ} (hm : m ≠ 0) (hw : w ≠ 0) :
    (Nat.gcd m (w % m)).factorization p =
      min (m.factorization p) (w.factorization p) := by
  rw [gcd_mod_preserved, Nat.factorization_gcd hm hw]
  rfl

/-- If the complementary carrier still contains the prime, its visible
exponent is exact. Otherwise the whole precision is unresolved. -/
public theorem depth_partition (a b : ℕ) :
    (if a-min a b=0 then (0, min a b) else (min a b,0)) =
      (if a≤b then (0,a) else (b,0)) := by
  by_cases h : a≤b
  · simp [h]
  · have h' : b<a := lt_of_not_ge h
    simp [h,min_eq_right h'.le, Nat.ne_of_gt (Nat.sub_pos_of_lt h')]

/-- Squaring the saturated carrier doubles the still unresolved precision,
so each prime eventually leaves the unresolved part. -/
public theorem finite_depth_resolution {a : ℕ} (ha : a>0) (b : ℕ) :
    b<a*2^(b+1) := by
  have h₁ : b < 2^b := Nat.lt_two_pow_self
  have h₂ : (1:ℕ)≤a := ha
  calc
    b < 2^b := h₁
    _ ≤ 2^(b+1) := by rw [pow_succ]; omega
    _ = 1 * 2^(b+1) := by simp
    _ ≤ a * 2^(b+1) := Nat.mul_le_mul_right _ h₂

/-- Remove the inherited linear lift before taking the quadratic norm. -/
public theorem split_cubic {R : Type*} [CommRing R] (x y : R) :
    x^3-y^3=(x-y)*(x^2+x*y+y^2) := by ring

/-- The three-term relative determinant over a cubic binomial quotient. -/
public theorem cubic_norm {R : Type*} [CommRing R] (u v w b : R) :
    u*(u*u-b*v*w)-b*w*(u*v-b*w*w)+b*v*(v*v-u*w) =
      u^3+b*v^3+b^2*w^3-3*b*u*v*w := by ring

/-- One congruence class has a representative at distance less than the
modulus from any integral lower endpoint. -/
public theorem round_into_interval (l r m : ℕ) (hm : m>0) :
    l≤l+((r+m-l%m)%m) ∧ l+((r+m-l%m)%m)<l+m := by
  have h := Nat.mod_lt (r+m-l%m) hm
  omega

/-- Exact terminal character arithmetic for the joint certificate. -/
public theorem joint_scalar_arithmetic :
    (61:ℕ)^54 %109=1 ∧ (185:ℕ)^189 %379=1 ∧
    (11:ℕ)^6 %13=12 ∧ (191:ℕ)^189 %379=1 ∧ (53:ℕ)^189 %379=378 := by
  decide

end Yamamura.SharedPrimaryLift
