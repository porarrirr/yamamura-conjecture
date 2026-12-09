module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

open Finset

namespace Yamamura.Research.WeightedReciprocalJet

variable {R : Type*} [CommRing R]

/-- The first-order reciprocal formula in a ring in which the increment
is square-zero. It also exhibits the inverse without a field assumption. -/
theorem reciprocal_jet (b c ε a : R) (hbc : b*c = 1) (hε : ε^2 = 0) :
    (b+ε*a)*(c-ε*a*c^2) = 1 := by
  linear_combination (1-ε*a*c)*hbc - a^2*c^2*hε

theorem weighted_geometric_identity (u : R) (n : ℕ) :
    (∑ i ∈ range n, (i : R)*u^i)*(1-u) =
      (∑ i ∈ range n, u^i)-1+(1-(n : R))*u^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, pow_succ u n, Nat.cast_succ]
    linear_combination ih

/-- The weighted reciprocal block, reduced modulo the square of the step.
The assumptions express that b is a unit and u is a nonidentity root of
unity whose geometric sum vanishes in the quotient ring. -/
theorem weighted_reciprocal_jet (b c ε u : R) (n : ℕ) (x : ℕ → R)
    (hbc : b*c = 1) (hε : ε^2 = 0) (hu : u^n = 1)
    (hgeom : ∑ i ∈ range n, u^i = 0)
    (hx : ∀ i ∈ range n, (b+ε*(i : R))*x i = 1) :
    (∑ i ∈ range n, u^i*x i)*(1-u) = ε*(n : R)*c^2 := by
  have hterm (i : ℕ) (hi : i ∈ range n) :
      x i = c-ε*(i : R)*c^2 := by
    have h1 := reciprocal_jet b c ε (i : R) hbc hε
    calc
      x i = x i * 1 := by simp
      _ = (c-ε*(i : R)*c^2)*((b+ε*(i : R))*x i) := by rw [← h1]; ring
      _ = c-ε*(i : R)*c^2 := by rw [hx i hi, mul_one]
  have hsum : (∑ i ∈ range n, u^i*x i) =
      (∑ i ∈ range n, u^i)*c - (∑ i ∈ range n, (i : R)*u^i)*(ε*c^2) := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hterm i hi]
    ring
  have hw := weighted_geometric_identity u n
  rw [hu,hgeom] at hw
  rw [hsum,hgeom]
  linear_combination -(ε*c^2)*hw

end Yamamura.Research.WeightedReciprocalJet
