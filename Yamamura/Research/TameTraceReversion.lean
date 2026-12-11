module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.TameTraceReversion

open Finset

noncomputable section

variable {F : Type*} [Field F] [CharZero F]

/-- Here x is the negative center value and b j is the (j−1)st inverse jet. -/
def unpaired (x : F) (b : ℕ → F) (j : ℕ) : F :=
  x^j / (j:F) * (b (j-1)-x*b j)

def endpoint (x : F) (b : ℕ → F) (j : ℕ) : F :=
  -(x^(j+1) / (j:F) * b j)

def paired (x : F) (b : ℕ → F) (j : ℕ) : F :=
  if j≤1 then 0 else -(x^j / ((j:F)*((j-1:ℕ):F)) * b (j-1))

theorem step (x : F) (b : ℕ → F) (j : ℕ) (h : 2≤j) :
    unpaired x b j=paired x b j + endpoint x b j-endpoint x b (j-1) := by
  have hj : (j:F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk : ((j-1:ℕ):F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : j-1+1=j := by omega
  rw [unpaired, paired, ite_eq_right (by omega), endpoint, endpoint, he, pow_succ]
  rw [Nat.cast_sub (by omega : 1≤j)] at hk ⊢
  simp only [Nat.cast_one] at hk ⊢
  field_simp [hj,hk]
  ring

/-- The consecutive paired terms leave precisely one boundary term. -/
theorem paired_sum (x : F) (b : ℕ → F) (hb : b 0=0) (K : ℕ) :
    (∑ i ∈ range K, unpaired x b (i+1)) =
    (∑ i ∈ range K, paired x b (i+1)) + endpoint x b K := by
  induction K with
  | zero => simp [endpoint]
  | succ K ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    cases K with
    | zero => simp [unpaired,paired,endpoint,hb]; ring
    | succ K =>
      rw [step _ _ _ (by omega)]
      rw [show K+1+1-1=K+1 by omega]
      ring

end

/-- At an odd prime the p-part of j(j−1) is at most half its larger index
in valuation notation; only one of the two adjacent indices is divisible by p. -/
theorem odd_power_bound (p b : ℕ) (hp : 3≤p) : 2*b+1≤p^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ]
    have hp' := Nat.mul_le_mul_left (p^b) hp
    have hq := Nat.one_le_pow b p (by omega)
    omega

/-- An index at least twice the target relative precision contributes zero
if the divided factor satisfies p^b ≤ j and the displacement has h ≥ 1. -/
theorem finite_cut (p j b h M : ℕ) (hp : 3≤p) (hh : 1≤h)
    (hb : p^b≤j) (hJ : 2*M≤j) : M≤j*h-b := by
  have h0 := (odd_power_bound p b hp).trans hb
  have hm := Nat.mul_le_mul_left j hh
  simp only [mul_one] at hm
  omega

/-- The ninth term is visible although it lies beyond nominal relative precision eight. -/
theorem ninth_resonance_arithmetic :
    10-2=8 ∧ 2+9-2=9 ∧ 8<9 ∧
    (55601+19683)%59049=16235 ∧ 19683=3^9 ∧ 59049=3^10 := by
  decide +kernel

theorem grouped_boundary_arithmetic :
    (10*3^8)%59049=6561 ∧ (52488+6561)%59049=0 := by
  decide +kernel

end Yamamura.Research.TameTraceReversion
