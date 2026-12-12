import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Yamamura.Research.AlignedPushdownHasseDefect

open scoped BigOperators

theorem absoluteSum {I : Type*} [Fintype I]
    (upper lower mismatch ratio : I → ZMod 2)
    (h : ∀ i, upper i+lower i=mismatch i+ratio i)
    (hu : ∑ i, upper i = 0) (hl : ∑ i, lower i = 0) :
    (∑ i, mismatch i) = (∑ i, ratio i) := by
  have ht : (∑ i, upper i)+(∑ i, lower i) =
      (∑ i, mismatch i)+(∑ i, ratio i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => h i)
  rw [hu, hl, zero_add] at ht
  have htwo : (2 : ZMod 2) = 0 := by decide
  apply eq_of_sub_eq_zero
  calc
    _ = ((∑ i, mismatch i)+(∑ i, ratio i))-2*(∑ i, ratio i) := by ring
    _ = 0 := by rw [← ht, htwo, zero_mul, sub_zero]

theorem nonconstantKernel {I : Type*} [Fintype I]
    (w : I → ZMod 2) (j : I) (hj : w j=0)
    (h : ∑ i, w i=1) : ∃ i, w i≠w j := by
  by_contra! hn
  have hz : (∑ i, w i) = 0 := Finset.sum_eq_zero (fun i _ => (hn i).trans hj)
  rw [h] at hz
  exact one_ne_zero hz

def mpow (m a k : ℕ) : ℕ :=
  ((List.range 18).foldl (fun (r, b, e) _ =>
    ((if e % 2 = 1 then r*b else r) % m, b*b % m, e/2))
    (1, a, k)).1

theorem anchor37 :
    mpow 5477 3695 37 = 375 ∧
    3947*3046*3677 % 5477 = 1260 ∧
    mpow 5477 1260 2738 = 1 ∧
    mpow 5477 ((5478-375)*(5478-3695)) 2738 = 5476 := by decide

theorem order37certificate :
    mpow 37 2 36 = 1 ∧ mpow 37 2 18 ≠ 1 ∧ mpow 37 2 12 ≠ 1 := by decide

end Yamamura.Research.AlignedPushdownHasseDefect
