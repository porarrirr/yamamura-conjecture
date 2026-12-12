import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace Yamamura.Research.PrimePowerSquarefreeKernelFiltration

def oddSupport (n : Nat) : Finset Nat :=
  n.factorization.support.filter fun p => n.factorization p % 2 = 1

def kernel (n : Nat) : Nat := ∏ p ∈ oddSupport n, p

theorem mem_oddSupport (n p : Nat) :
    p ∈ oddSupport n ↔ n.factorization p % 2 = 1 := by
  rw [oddSupport, Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · exact And.right
  · intro hp
    exact ⟨by omega, hp⟩

theorem oddSupport_eq_of_mul_square (L U t : Nat)
    (hL : L ≠ 0) (hU : U ≠ 0) (h : L*U = t*t) :
    oddSupport L = oddSupport U := by
  have ht : t ≠ 0 := by
    intro ht
    exact (Nat.mul_ne_zero hL hU) (by simpa only [ht, Nat.zero_mul] using h)
  ext p
  rw [mem_oddSupport, mem_oddSupport]
  have hp := congrArg (fun n : Nat => n.factorization p) h
  rw [Nat.factorization_mul hL hU, Nat.factorization_mul ht ht,
    Finsupp.add_apply, Finsupp.add_apply] at hp
  omega

theorem kernel_congruence_of_mul_square (L U t M h : Nat)
    (hL : L ≠ 0) (hU : U ≠ 0) (hs : L*U = t*t)
    (hUclasses : ∀ p ∈ oddSupport U, (p : ZMod M)^h = 1) :
    (kernel L : ZMod M)^h = 1 := by
  rw [kernel, oddSupport_eq_of_mul_square L U t hL hU hs, Nat.cast_prod, ← Finset.prod_pow]
  exact Finset.prod_eq_one hUclasses

theorem kernel_congruence_obstruction (L U M h : Nat)
    (hL : L ≠ 0) (hU : U ≠ 0)
    (hUclasses : ∀ p ∈ oddSupport U, (p : ZMod M)^h = 1)
    (hLclass : (kernel L : ZMod M)^h ≠ 1) :
    ¬ ∃ t : Nat, L*U = t*t := by
  rintro ⟨t, hs⟩
  exact hLclass (kernel_congruence_of_mul_square L U t M h hL hU hs hUclasses)

end Yamamura.Research.PrimePowerSquarefreeKernelFiltration
