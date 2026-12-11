import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Yamamura.Research.NearRootReciprocalTail

open Polynomial
open scoped Polynomial

/-- The reciprocal tail, with constant coefficient at position t+1. -/
noncomputable def tail (F : Type*) [Field F] (b t : ℕ) : F[X] :=
  ∑ i ∈ Finset.range b, monomial i (((t+1+i : ℕ) : F)⁻¹)

/-- The derivative relation for the actual reciprocal tail. In characteristic
    p the required denominators are units when b+t=p-1. -/
theorem tail_differential {F : Type*} [Field F] (b t : ℕ)
    (hn : ∀ i ∈ Finset.range b, ((t+1+i : ℕ) : F) ≠ 0) :
    X * (tail F b t).derivative + C ((t+1 : ℕ) : F) * tail F b t =
      ∑ i ∈ Finset.range b, monomial i (1 : F) := by
  unfold tail
  rw [derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have aux (z : F) : X * (monomial i z).derivative = monomial i (z * (i : F)) := by
    cases i with
    | zero => simp
    | succ n => rw [derivative_monomial_succ, X_mul_monomial, Nat.cast_succ]
  rw [aux, C_mul_monomial, ← map_add]
  congr 1
  push_cast at hn ⊢
  have hne : ((t : F)+1+(i : F)) ≠ 0 := hn i hi
  field_simp
  ring

theorem eval_tail_at_root {F : Type*} [Field F] (Q S : F[X]) (d a : F)
    (h : X * Q.derivative + C d * Q = S) (ha : Q.eval a = 0) :
    a * Q.derivative.eval a = S.eval a := by
  simpa [ha] using congrArg (Polynomial.eval a) h

theorem eval_second_at_double_root {F : Type*} [Field F] (Q S : F[X]) (d a : F)
    (h : X * Q.derivative + C d * Q = S) (ha : Q.derivative.eval a = 0) :
    a * Q.derivative.derivative.eval a = S.derivative.eval a := by
  have h' := congrArg (fun f : F[X] => f.derivative.eval a) h
  simpa [derivative_add, derivative_mul, ha] using h'

/-- Eliminate the common simple factor's derivative from the two factorizations. -/
theorem companion_at_root {F : Type*} [Field F] (a c r j v : F) (t : ℕ)
    (ha : a ≠ 0) (hc : j*c = -a⁻¹) (hr : j*r = -a⁻¹*v*(a^t)⁻¹) :
    c*v = r*a^t := by
  have hj : j ≠ 0 := by
    intro h
    subst j
    simp [ha] at hc
  apply mul_left_cancel₀ hj
  calc
    j*(c*v) = (j*c)*v := by ring
    _ = -(a⁻¹)*v := by rw [hc]
    _ = (j*r)*a^t := by rw [hr, mul_assoc (-(a⁻¹)*v), inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    _ = j*(r*a^t) := by ring

/-- Abstract degree step of the complementary-root bound. J is the product
    of all distinct rational roots; R=Q/J, c=(X^(p-1)-1)/J. -/
theorem companion_card_bound {F : Type*} [Field F] [DecidableEq F]
    (c S R : F[X]) (t p r : ℕ) (xs : Finset F)
    (hc : c ≠ 0) (hS : S ≠ 0) (hT : 1 ≤ t)
    (hdc : c.natDegree + r + 1 = p) (hdS : S.natDegree + 1 = t)
    (hdR : R.natDegree + r + t + 2 = p)
    (hxsize : r ≤ xs.card + 1)
    (hx : ∀ a ∈ xs, c.eval a * S.eval a = R.eval a * a^t) :
    2*r + 1 ≤ p+t := by
  let E := c*S-R*X^t
  have hl : (c*S).natDegree = c.natDegree + S.natDegree := natDegree_mul hc hS
  have hr : (R*X^t).natDegree ≤ R.natDegree+t := by
    simpa only [natDegree_X_pow] using natDegree_mul_le (p := R) (q := (X : F[X])^t)
  have hlt : (R*X^t).natDegree < (c*S).natDegree := by omega
  have hdeg : E.natDegree = c.natDegree + S.natDegree := by
    rw [show E = c*S-R*X^t by rfl, natDegree_sub_eq_left_of_natDegree_lt hlt, hl]
  have hE : E ≠ 0 := by
    intro he
    have hd : E.natDegree = 0 := by rw [he, natDegree_zero]
    omega
  have hcard : xs.card ≤ E.natDegree :=
    card_le_degree_of_subset_roots (fun a ha => by
      rw [mem_roots hE]
      have ha' : a ∈ xs := by simpa using ha
      change E.eval a = 0
      simp [E, hx a ha'])
  omega

/-- Near a square root, the missing tail has length about twice the gap. -/
theorem near_root_division (p h : ℕ) (hh : 2*h ≤ p) :
    (p-h)^2 = p*(p-2*h)+h^2 := by
  have h₁ : p = (p-h)+h := by omega
  have h₂ : p-h = (p-2*h)+h := by omega
  zify at h₁ h₂ ⊢
  nlinarith [congrArg (fun x : ℤ => x * (p : ℤ)) h₂,
    congrArg (fun x : ℤ => x * (h : ℤ)) h₁,
    congrArg (fun x : ℤ => x * ((p-h : ℕ) : ℤ)) h₁]

theorem obstruction_at_repeat {F : Type*} [Field F] (a : F) (p b t : ℕ)
    (hp : p = b+t+1) (h : a^b=1) : a^p=a^(t+1) := by
  rw [hp, add_assoc, pow_add, h, one_mul]

/-- The two bounds used to make the Stepanov homogeneous conditions fewer
    than coefficients. The auxiliary nonvanishing theorem is separate. -/
theorem stephanov_budget (A B M t k : ℕ)
    (hM : 4*M ≤ B^2) (hA : t*B+(k+1)*(B+M) ≤ A) (hPos : 0 < A*B) :
    M*(A+t*B+(k+1)*(B+M)) < A*B*B := by
  have hm : M*(A+t*B+(k+1)*(B+M)) ≤ M*(2*A) :=
    Nat.mul_le_mul_left M (by omega)
  have hb := Nat.mul_le_mul_left A hM
  have hB : 0 < B := by
    by_contra! h
    have : B = 0 := by omega
    simp [this] at hPos
  have hpos : 0 < A*B*B := Nat.mul_pos hPos hB
  nlinarith

/-- Euler character replay after the independent finite-field resultants. -/
theorem exact_sign_controls :
    (17 : ℕ)^21 % 43 = 1 ∧ (9 : ℕ)^23 % 47 = 1 ∧
      (47 : ℕ)^26 % 53 = 1 ∧ (66 : ℕ)^33 % 67 = 66 := by
  norm_num

end Yamamura.Research.NearRootReciprocalTail
