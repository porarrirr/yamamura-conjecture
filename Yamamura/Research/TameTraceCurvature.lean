module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.TameTraceCurvature

theorem quadratic_pair {F : Type*} [Field F] (x A B : F) (hx : x ≠ 0) :
    (A+B*x)*(A+B*x⁻¹)=A^2+(x+x⁻¹)*A*B+B^2 := by
  calc
    (A+B*x)*(A+B*x⁻¹)=A^2+(x+x⁻¹)*A*B+B^2*(x*x⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hx, mul_one]

theorem contrast {F : Type*} [Field F] (x A B : F) (hx : x ≠ 0) :
    x*(A+B*x⁻¹)-(A+B*x)=(x-1)*(A-B) := by
  calc
    x*(A+B*x⁻¹)-(A+B*x)=(x-1)*(A-B)+B*(x*x⁻¹-1) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hx, sub_self, mul_zero, add_zero]

/-- Curvature after the change to the trace coordinate, at a stationary pair. -/
theorem curvature {F : Type*} [Field F] (x A B c : F)
    (h0 : x ≠ 0) (h1 : x-1 ≠ 0)
    (ht : (x+x⁻¹)^2-4 ≠ 0) :
    c*(x⁻¹/(x-1))*(A+B*x⁻¹) + c*(x⁻¹)^4*(x/(x⁻¹-1))*(A+B*x) =
      (1-(x⁻¹)^2)^2*(c*(A-B)/((x+x⁻¹)^2-4)) := by
  have hminus : 1-x ≠ 0 := by
    intro he
    exact h1 (by rw [← sub_eq_zero.mp he, sub_self])
  have lhs :
      c*(x⁻¹/(x-1))*(A+B*x⁻¹)+c*(x⁻¹)^4*(x/(x⁻¹-1))*(A+B*x) =
        c*(A-B)*(x⁻¹)^2 := by
    field_simp [h0,h1,hminus]; ring
  have hfactor : 1-(x⁻¹)^2=x⁻¹*(x-x⁻¹) := by
    rw [mul_sub,inv_mul_cancel₀ h0,pow_two]
  have htrace : (x-x⁻¹)^2=(x+x⁻¹)^2-4 := by
    calc
      (x-x⁻¹)^2=(x+x⁻¹)^2-4*(x*x⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h0,mul_one]
  rw [lhs,hfactor,mul_pow,htrace,div_eq_mul_inv]
  let D := (x+x⁻¹)^2-4
  change c*(A-B)*(x⁻¹)^2 = ((x⁻¹)^2*D)*(c*(A-B)*D⁻¹)
  calc
    _ = ((x⁻¹)^2*(c*(A-B)))*(D*D⁻¹) := by rw [mul_inv_cancel₀ ht,mul_one]; ac_rfl
    _ = _ := by ac_rfl

/-- If both coordinates already have a common factor r, multiplication gains r,
apart from the product of the two errors. -/
theorem multiplied_errors {R : Type*} [CommRing R] (r s a b u v : R) :
    (r*a+r*s*u)*(r*b+r*s*v)-(r*a)*(r*b) =
      (r*s)*r*(u*b+v*a+s*u*v) := by ring

private theorem base_three_bound (p k : ℕ) (hp : 3≤p) :
    k+3≤p^(k+1) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ]
    have hm := Nat.mul_le_mul_right (p^(k+1)) hp
    have hpos : 1 ≤ p^(k+1) := by
      exact Nat.one_le_pow _ _ (by omega)
    rw [mul_comm 3, mul_comm p] at hm
    omega

theorem basic_taylor_precision (p j b : ℕ) (hp : 3≤p) (hj : 2≤j) (h : p^b≤j) :
    b+2≤j := by
  cases b with
  | zero => simpa using hj
  | succ b =>
    have h' := base_three_bound p b hp
    omega

theorem third_taylor_precision (p j b : ℕ) (hp : 3≤p) (hj : 3≤j)
    (h : p^b≤j) (hc : p≠3 ∨ j≠3) : b+3≤j := by
  cases b with
  | zero => simpa using hj
  | succ b =>
    cases b with
    | zero =>
      simp at h
      omega
    | succ b =>
      have h0 := base_three_bound p b hp
      have hm := Nat.mul_le_mul_right (p^(b+1)) hp
      have hpos : 1 ≤ p^(b+1) := Nat.one_le_pow _ _ (by omega)
      rw [mul_comm 3, mul_comm p] at hm
      rw [pow_succ] at h
      omega

open Mathlib.Tactic.Primality

theorem controls :
    (11:ℕ).Prime ∧ (13:ℕ).Prime ∧ (31:ℕ).Prime ∧ (41:ℕ).Prime ∧ (9281:ℕ).Prime := by
  norm_num

theorem actual_squareclasses :
    powMod 29 15 31=30 ∧ powMod 22 20 41=40 ∧
    6*2^13≤4*117^2 ∧ 4*117^2<7*2^13 ∧ 11^3≤117^2 ∧ 117^2<11^4 := by
  decide +kernel

end Yamamura.Research.TameTraceCurvature
