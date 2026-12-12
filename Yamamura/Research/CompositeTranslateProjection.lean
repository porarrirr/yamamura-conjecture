module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring

/-! Finite word projection used to filter the odd-place translate pairings. -/

namespace Yamamura.Research.CompositeTranslateProjection
open Finset

private theorem add_self_bit (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Summing over a translation-stable packet kills any word fixed by a
nontrivial order-two element in the packet. -/
public theorem involution_packet_zero {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (f : G → ZMod 2) (h x : G)
    (h2 : h * h = 1) (hne : h ≠ 1)
    (hS : ∀ a ∈ S, a * h ∈ S) (hf : ∀ a, f (a * h) = f a) :
    (∑ a ∈ S, f (x * a)) = 0 := by
  refine Finset.sum_involution (fun a _ => a * h) ?_ ?_ hS ?_
  · intro a _
    rw [← mul_assoc, hf, add_self_bit]
  · intro a _ _ he
    exact hne (mul_left_cancel (show a * h = a * 1 by simpa using he))
  · intro a _
    rw [mul_assoc, h2, mul_one]

/-- A difference of translates in characteristic two. -/
public def difference {G : Type*} [Mul G] (h : G) (f : G → ZMod 2) (x : G) :
    ZMod 2 := f x + f (x * h)

public theorem difference_kills_fixed {G : Type*} [Mul G]
    (h : G) (f : G → ZMod 2) (hf : ∀ x, f (x * h) = f x) :
    difference h f = 0 := by
  funext x
  exact (congrArg (fun a => f x + a) (hf x)).trans (add_self_bit _)

public theorem difference_commutes {G : Type*} [CommSemigroup G]
    (g h : G) (f : G → ZMod 2) :
    difference g (difference h f) = difference h (difference g f) := by
  funext x
  simp only [difference, mul_assoc, mul_comm g h]
  ring

/-- Changing a divided unit by an inertia uniformizer character affects only
the product of valuation parities. -/
public theorem inertia_bit_change (delta e u E U c : ZMod 2) :
    (delta * e * E + e * (U + E*c) + u * E) +
      (delta * e * E + e * U + u * E) = e * E * c := by
  calc
    _ = (delta * e * E + e*U + u*E) + (delta * e * E + e*U + u*E) +
          e*E*c := by ring
    _ = _ := by rw [add_self_bit, zero_add]

public def harmonicFactorialNumerator (n : ℕ) : ℕ :=
  ((List.range n).map (fun j => n.factorial / (j+1))).sum

/-- Finite residue front for the ternary parent recurrence.
The recurrence itself is used in the companion mathematical note. -/
public theorem ternary_front :
    ([1,2,6,7,8,21,22,23,66,67,68].filter
      (fun n => harmonicFactorialNumerator n % 3^(n/3+n/9+n/27+1) == 0) = [2,7,22]) := by decide

/-- The exact projected words of the two constant-one anchors. -/
public theorem composite_anchor_words :
    (([1,0,0,0,1,1,0,0] : List (ZMod 2)).sum = 1) ∧
    (([1,0,0,1,0,0,0,1] : List (ZMod 2)).sum = 1) := by decide

end Yamamura.Research.CompositeTranslateProjection
