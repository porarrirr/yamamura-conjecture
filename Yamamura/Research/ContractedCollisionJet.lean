module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Nat.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Yamamura.Research.ContractedCollisionJet

theorem zero_channel {q i j : ℕ} (hq : 0<q) (hi : i<q) (hj : j<q) :
    (i+j)%q=0 ↔ (i=0 ∧ j=0) ∨ i+j=q := by
  constructor
  · intro h
    have z := Nat.mod_add_div (i+j) q
    have s : (i+j)/q < 2 := (Nat.div_lt_iff_lt_mul hq).2 (by rw [Nat.mul_comm 2 q, Nat.mul_comm q 2, Nat.two_mul]; omega)
    have hz := Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ s)
    rcases hz with hz | hz
    · rw [h,hz,Nat.mul_zero,Nat.zero_add] at z
      omega
    · rw [h,hz,Nat.mul_one,Nat.zero_add] at z
      exact Or.inr z.symm
  · rintro (⟨rfl,rfl⟩| h)
    · simp
    · simp [h]

theorem zero_channel_carry {M : Type*} [Monoid M] (x : M)
    {q i j : ℕ} (hq : 0<q) (hi : i<q) (hj : j<q) (hm : (i+j)%q=0) :
    x^i*x^j = if i=0 then 1 else x^q := by
  rw [←pow_add]
  rcases (zero_channel hq hi hj).1 hm with ⟨rfl,rfl⟩ | h
  · simp
  · have h0 : i≠0 := by omega
    simp [h0,h]

end Yamamura.Research.ContractedCollisionJet
