module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Yamamura

theorem zmod_sum_univ_eq_zero_of_odd_prime (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    ∑ x : ZMod p, x = 0 := by
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    exact (by decide : ¬ Odd 2) hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hpprime : p.Prime := Fact.out
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro hz
    have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact hpprime.ne_one h
    · exact hp2 h
  refine Finset.sum_involution (fun x _ => -x) ?_ ?_ ?_ ?_
  · intro x _
    exact add_neg_cancel x
  · intro x _ hx hxx
    apply hx
    have h2x : (2 : ZMod p) * x = 0 := by
      calc (2 : ZMod p) * x = x + x := two_mul x
      _ = x + -x := congrArg (fun y => x + y) hxx.symm
      _ = 0 := add_neg_cancel x
    exact (mul_eq_zero.mp h2x).resolve_left h2
  · intro x _
    simp
  · intro x _
    simp

theorem zmod_sum_inv_eq_zero_of_odd_prime (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    ∑ x : ZMod p, x⁻¹ = 0 := by
  calc
    ∑ x : ZMod p, x⁻¹ = ∑ x : ZMod p, x := by
      simpa using Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x : ZMod p => x)
    _ = 0 := zmod_sum_univ_eq_zero_of_odd_prime p hp

end Yamamura
