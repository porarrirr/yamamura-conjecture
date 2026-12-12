module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.BandThreeUnboundedCollisions

open Polynomial

/-- The partial-fraction numerator at one of its distinct poles
has a single surviving term, independent of cancellation in its leading coefficient. -/
theorem pole_value {ι F : Type*} [DecidableEq ι] [Field F]
    (s : Finset ι) (i : ι) (hi : i∈s) (a z : ι → F) :
    (∑ j ∈ s, a j * ∏ k ∈ s.erase j, (z k-z i)) =
      a i * ∏ k ∈ s.erase i, (z k-z i) := by
  apply Finset.sum_eq_single_of_mem i hi
  intro j hj hji
  have hc : i∈s.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩
  rw [Finset.prod_eq_zero hc (sub_self (z i)),mul_zero]

/-- Distinct poles and one nonzero partial fraction residue give a
nonzero evaluation, so the numerator cannot vanish identically. -/
theorem pole_nonzero {ι F : Type*} [DecidableEq ι] [Field F]
    (s : Finset ι) (i : ι) (hi : i∈s) (a z : ι → F)
    (ha : a i≠0) (hz : ∀ k∈s.erase i, z k≠z i) :
    (∑ j ∈ s, a j * ∏ k ∈ s.erase j, (z k-z i)) ≠0 := by
  rw [pole_value s i hi]
  exact mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr (fun k hk => sub_ne_zero.mpr (hz k hk)))

theorem band3_two_root_marker {F : Type*} [Field F]
    (x y : F) (h0 : x+y=-(3/2)) (h1 : x*y=3) :
    (1-x)*(1-y)=1+(3/2)+3 := by
  calc
    _ = 1-(x+y)+x*y := by ring
    _ = _ := by rw [h0,h1,sub_neg_eq_add]

theorem fixture_primes :
    Nat.Prime 58427 ∧ Nat.Prime 59183 ∧ Nat.Prime 60383 ∧
    Nat.Prime 61007 ∧ Nat.Prime 62171 ∧ Nat.Prime 76159 := by norm_num

theorem compatible_nonsplit_modulus :
    Nat.gcd ((58427-1)/2) 227985784010710 = 1 := by decide +kernel

end Yamamura.Research.BandThreeUnboundedCollisions
