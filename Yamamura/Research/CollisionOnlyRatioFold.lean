import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Yamamura.Research.CollisionOnlyRatioFold

/-- The odd-part projection commutes with the product of half-depth units.
The common image is raised to the sum of the valuation weights. -/
theorem project_weighted_product {G ι : Type*} [CommGroup G]
    (s : Finset ι) (x : ι → G) (weight : ι → ℕ) (H : ℕ) (d : G)
    (hs : ∀ i ∈ s, x i ^ H = d) :
    (∏ i ∈ s, x i ^ weight i) ^ H = d ^ (∑ i ∈ s, weight i) := by
  rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← pow_mul, mul_comm (weight i) H, pow_mul, hs i hi]

/-- Sums of depths weighted by odd relative degrees have the unweighted parity. -/
theorem weighted_depth_mod_two {ι : Type*} (s : Finset ι)
    (e d : ι → ℕ) (he : ∀ i ∈ s, e i % 2 = 1) :
    (∑ i ∈ s, e i * d i) % 2 = (∑ i ∈ s, d i) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := he i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, e j % 2 = 1 := by
      intro j hj
      exact he j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [Nat.add_mod, Nat.add_mod (d i), Nat.mul_mod, hi', one_mul, Nat.mod_mod,
      ih hs]

/-- Equal inverse depths modulo four cancel the paired half-depth correction. -/
theorem inverse_pair_half_depth (a b : ℕ) (h : a % 4 = b % 4) :
    ((a+b)/2)%2 = a%2 := by
  omega

end Yamamura.Research.CollisionOnlyRatioFold
