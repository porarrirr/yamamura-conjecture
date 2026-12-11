module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.NearSquareCauchyCut

open scoped BigOperators

variable {K : Type*} [Field K]

def cauchyRow (t x y : K) (k : ℕ) : K :=
  ∑ j ∈ Finset.range k, y^j/(x+t*(j:K))

/-- The exact telescoping shift has only the two endpoint poles. -/
theorem cauchyRow_shift (t x y : K) (k : ℕ) :
    cauchyRow t x y k-y*cauchyRow t (x+t) y k =
      1/x-y^k/(x+t*(k:K)) := by
  induction k with
  | zero => simp [cauchyRow]
  | succ k ih =>
    unfold cauchyRow at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hshift :
        y * (y^k/(x+t+t*(k:K))) = y^(k+1)/(x+t*((k+1:ℕ):K)) := by
      rw [← mul_div_assoc, ← pow_succ']
      congr 1
      push_cast
      ring
    rw [mul_add, hshift]
    linear_combination ih

/-- Three affine constraints on two variables annihilate the determinant
of their augmented rows. -/
theorem affine_minor_zero (a b c d e f g h i y z : K)
    (h1 : a*y+b*z+c=0) (h2 : d*y+e*z+f=0) (h3 : g*y+h*z+i=0) :
    (d*h-g*e)*c+(g*b-a*h)*f+(a*e-d*b)*i=0 := by
  linear_combination (d*h-g*e)*h1+(g*b-a*h)*h2+(a*e-d*b)*h3

/-- The coefficient system of the extreme clipped band has no solution.
The three scaled symmetric coefficients do not require division. -/
theorem extreme_coefficient_cut (t y C E1 E2 E3 : K)
    (ht : t≠0) (htm : t-1≠0) (htp : t+1≠0) (ht2 : t-2≠0)
    (h2 : (2:K)≠0)
    (he1 : 2*E1=t*(t-1))
    (he2 : 24*E2=t*(t-1)*(t-2)*(3*t-1))
    (he3 : 48*E3=t^2*(t-1)^2*(t-2)*(t-3))
    (h0 : C*(1-y)=1-y)
    (h1 : C*(t^2-(1+y)*E1)=t^2+(1-y)*t*E1)
    (h2c : C*(-t^2*E1+(1-y)*E2)=t^3*E1+(1-y)*t^2*E2)
    (h3c : C*(t^2*E2-(1+y)*E3)=t^4*E2+(1-y)*t^3*E3) :
    False := by
  have he : E1≠0 := by
    intro hz
    apply mul_ne_zero ht htm
    simpa [hz] using he1.symm
  by_cases hy : y=1
  · subst y
    have htE : C=t := by
      have hprod : t*(C-t)=0 := by linear_combination h1+C*he1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left ht)
    rw [htE] at h2c
    have hz : (2:K)*t^3*E1=0 := by linear_combination -h2c
    exact (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 3 ht)) he) hz
  · have hc : C=1 := by
      have hz : (C-1)*(1-y)=0 := by linear_combination h0
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (Ne.symm hy)))
    rw [hc] at h1 h3c
    have hyc : (t-1)*y=t+1 := by
      have hz : E1*((t-1)*y-(t+1))=0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left he)
    have hsq : 1-t^2≠0 := by
      intro hz
      apply mul_ne_zero htm htp
      linear_combination -hz
    have hh : (t-1)*t^2*E2-2*t*E3=0 := by
      have hz : (1-t^2)*((t-1)*t^2*E2-2*t*E3)=0 := by
        linear_combination (t-1)*h3c+(1-t^3)*E3*hyc
      exact (mul_eq_zero.mp hz).resolve_left hsq
    have hfin : (2:K)*(t+1)*(t-1)^2*(t-2)*t^3=0 := by
      linear_combination 24*hh-(t-1)*t^2*he2+t*he3
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 htp)
      (pow_ne_zero 2 htm)) ht2) (pow_ne_zero 3 ht)) hfin

/-- The two reconstructed moment identities imply the relevant linear
congruence after removing the small unit factors. -/
theorem localization_consequence (q t : K)
    (ht : t≠0) (hm : t-1≠0) (hp : t+1≠0)
    (ha : t*(t-1)*(t+1)*(10*t^2+7*t-2)=0)
    (hb : q*t-q+120*t^4-26*t^3-121*t^2+28*t-1=0) :
    q=10*t-3 := by
  have hP := (mul_eq_zero.mp ha).resolve_left (mul_ne_zero (mul_ne_zero ht hm) hp)
  have hq : (t-1)*(q-(10*t-3))=0 := by
    linear_combination hb-(12*t^2-11*t-1)*hP
  exact sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hm)

theorem no_large_row_congruence (p t q : ℕ) (hq : 10≤q) (ht : q<t)
    (hb : q*(t+1)<p) : ¬ Nat.ModEq p q (10*t-3) := by
  have h1 : 10*t ≤ q*(t+1) := Nat.mul_le_mul hq (Nat.le_succ t)
  have h2 : q<p := by
    calc
      q = q*1 := (Nat.mul_one q).symm
      _ ≤ q*(t+1) := Nat.mul_le_mul_left q (Nat.succ_le_succ (Nat.zero_le t))
      _ < p := hb
  have h3 : 10*t-3<p := by omega
  intro h
  change q%p=(10*t-3)%p at h
  rw [Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3] at h
  omega

/-- Once equality at the long boundary is removed, the least mixed
digit increases by t-1 for odd relative length. -/
theorem mixed_digit_floor (t q r : ℕ) (ht : 3≤t) (hodd : Odd t)
    (hr : r<t) (hlong : r<q) (hshort : t-r<q) :
    t^2+4*t ≤ 2*(t*q+r)+1 := by
  obtain ⟨k,hk⟩ := hodd
  have hc : t+3≤2*q := by omega
  have hr' : t+1≤q+r := by omega
  have h1 := Nat.mul_le_mul_left (t-1) hc
  have h2 := Nat.mul_le_mul_left 2 hr'
  have ht1 : t-1+1=t := by omega
  calc
    t^2+4*t = (t-1)*(t+3)+2*(t+1)+1 := by
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 1≤t by omega)
      rw [hs]; simp; ring
    _ ≤ (t-1)*(2*q)+2*(q+r)+1 := by omega
    _ = 2*(t*q+r)+1 := by
      calc
        (t-1)*(2*q)+2*(q+r)+1 = 2*((t-1+1)*q+r)+1 := by ring
        _ = _ := by rw [ht1]

end Yamamura.Research.NearSquareCauchyCut
