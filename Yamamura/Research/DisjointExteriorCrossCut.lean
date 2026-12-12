module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.DisjointExteriorCrossCut

/-- Two distinct Frobenius orbits with norms one also make their
combined exterior coordinate a distinct norm-one subset. -/
theorem union_norm_one {ι R : Type*} [DecidableEq ι] [CommMonoid R]
    (s t : Finset ι) (w : ι → R) (f : ℕ)
    (hdis : Disjoint s t) (hs : s.card = f) (ht : t.card = f)
    (hN₁ : (∏ i ∈ s, w i) = 1) (hN₂ : (∏ i ∈ t, w i) = 1) :
    (s ∪ t).card = 2*f ∧ (∏ i ∈ s ∪ t, w i) = 1 := by
  constructor
  · rw [Finset.card_union_of_disjoint hdis, hs, ht, two_mul]
  · rw [Finset.prod_union hdis, hN₁, hN₂, one_mul]

/-- The integral shift-chain contraction of the exterior companion
eliminates a deterministic chain without dividing by the target. -/
theorem shift_chain {R : Type*} [CommMonoid R] (lam : R) (u : ℕ → R)
    (h : ∀ i, u (i+1) = lam * u i) (k : ℕ) :
    u k = lam ^ k * u 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [h k, ih, pow_succ, mul_comm, mul_assoc]

/-- Conversely the initial coordinate determines all deterministic shifts. -/
theorem shift_chain_unique {R : Type*} [CommMonoid R] (lam : R) (u v : ℕ → R)
    (hu : ∀ i, u (i+1) = lam * u i)
    (hv : ∀ i, v (i+1) = lam * v i) (h₀ : u 0 = v 0) : u = v := by
  funext k
  rw [shift_chain lam u hu k, shift_chain lam v hv k, h₀]

end Yamamura.Research.DisjointExteriorCrossCut
