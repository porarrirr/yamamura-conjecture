module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Yamamura.Research.SplitQuadraticDepthLedger

/-- Evaluation at a primitive character annihilates a nontrivially periodic row. -/
theorem primitive_shift_zero {K : Type*} [Field K] {z w : K} {j : ℕ}
    (hshift : z^j * w = w) (hroot : z^j ≠ 1) : w = 0 := by
  have h : (z^j - 1) * w = 0 := by rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hroot)

/-- Cyclotomic-unit cocycle, the algebraic input to Frobenius shift. -/
def unitEval {K : Type*} [Field K] (z : K) (a : ℕ) : K :=
  (1-z^a)/(1-z)

theorem unit_cocycle {K : Type*} [Field K] (z : K) (a b : ℕ)
    (hz : z ≠ 1) (hb : z^b ≠ 1) :
    unitEval z (b*a) = unitEval (z^b) a * unitEval z b := by
  unfold unitEval
  rw [pow_mul]
  field_simp [sub_ne_zero.mpr hz.symm, sub_ne_zero.mpr hb.symm]

/-- Inversion-invariant quadratic-unit correction, before taking its character. -/
theorem monomial_adjustment {K : Type*} [Field K] {z u : K}
    (hz : z ≠ 0) : z⁻¹ * (z^2 * u) = z*u := by
  rw [pow_two, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

open Polynomial in
/-- Exact leading-power correction when a resultant's second entry is reduced.
    Here R is the remainder of the selected stationary factor after deflation. -/
theorem short_padded_resultant {K : Type*} [Field K]
    (H T R Q : K[X]) (L : ℕ) (hT : R + H*Q = T)
    (hQ : Q.natDegree + H.natDegree ≤ L) (hR : R.natDegree ≤ L) :
    resultant T H L H.natDegree =
      (-1)^(L*H.natDegree) * (H.leadingCoeff^(L-R.natDegree) *
        resultant H R H.natDegree R.natDegree) := by
  calc
    _ = (-1)^(L*H.natDegree) * resultant H T H.natDegree L :=
      resultant_comm _ _ _ _
    _ = (-1)^(L*H.natDegree) * resultant H R H.natDegree L := by
      rw [← hT, resultant_add_mul_right _ _ _ _ _ hQ le_rfl]
    _ = _ := by
      have hpad := resultant_add_right_deg H R H.natDegree R.natDegree
        (L-R.natDegree) le_rfl
      rw [Nat.add_sub_of_le hR] at hpad
      rw [hpad, Polynomial.leadingCoeff]

/-- Two depth-one packets in the same quadratic branch. -/
theorem same_branch_defects :
    (1 + 1 : ℤ) % 4 = 2 ∧ (1 - 1 : ℤ) % 4 = 0 := by decide

/-- Reflecting the lower layer switches the only nonzero defect. -/
theorem opposite_branch_defects :
    (1 + (-1) : ℤ) % 4 = 0 ∧ (1 - (-1) : ℤ) % 4 = 2 := by decide

def eulerBit (p x : ℕ) : Bool := x^((p-1)/2) % p != 1

/-- The word of cyclotomic unit signs for a split root. -/
def cyclotomicBits (q j p x : ℕ) : ℕ :=
  (List.range (q^(j-1))).foldl
    (fun a i =>
      let e := (1+q)^i % q^j
      if eulerBit p ((p+1-(x^e % p))%p) == eulerBit p ((p+1-(x%p))%p)
      then a else a+2^i) 0

/-- Polynomial remainder in characteristic two, with bits as coefficients. -/
def binaryRemainder (a divisor width degree : ℕ) : ℕ :=
  ((List.range width).reverse).foldl
    (fun a i =>
      let k := i + degree
      if a.testBit k then a ^^^ (divisor <<< i) else a) a

set_option maxRecDepth 4000 in
example : cyclotomicBits 3 3 109 80 = 0x18a := by decide

set_option maxRecDepth 4000 in
set_option exponentiation.threshold 1024 in
example : cyclotomicBits 5 3 751 693 = 0x6dbec0 := by decide

example : binaryRemainder 0x18a 0x49 3 6 = 0x3c := by decide
example : binaryRemainder 0x6dbec0 0x108421 5 20 = 0xea606 := by decide

example : 2^6 % 9 = 1 ∧ 2^3 % 9 ≠ 1 ∧ 2^2 % 9 ≠ 1 := by decide
example : 2^20 % 25 = 1 ∧ 2^10 % 25 ≠ 1 ∧ 2^4 % 25 ≠ 1 := by decide

set_option exponentiation.threshold 100000 in
example : (3^21030 : ℕ) / 19^7845 = 109 ∧ (3^21030 : ℕ) / 109^4923 = 4067 := by
  decide

set_option exponentiation.threshold 100000 in
example : (5^27126 : ℕ) / 151^8700 = 1448 ∧
    (5^27126 : ℕ) / 751^6592 = 11012 := by
  decide

example : 45205291 = (6890 : ℕ) * 6561 + 1 := by decide

end Yamamura.Research.SplitQuadraticDepthLedger
