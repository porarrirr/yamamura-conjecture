module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.Aligned237Lift

theorem twist_in_fibre {R : Type*} [CommMonoid R] {q j : ℕ}
    {x y ω : R} (hx : x^q = y) (hw : ω^q = 1) : (x * ω^j)^q = y := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm j q, pow_mul, hx, hw, one_pow, mul_one]

theorem all_fibre_roots {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {x y z ω : K} (hx0 : x ≠ 0) (hx : x^n = y) (hz : z^n = y)
    (hw : IsPrimitiveRoot ω n) :
    ∃ j < n, z = x * ω^j := by
  have hy : y ≠ 0 := hx ▸ pow_ne_zero n hx0
  have hh : (z/x)^n = 1 := by rw [div_pow, hz, hx, div_self hy]
  obtain ⟨j,hj,hj'⟩ := hw.eq_pow_of_pow_eq_one hh
  exact ⟨j,hj, by rw [hj', mul_comm, div_mul_cancel₀ _ hx0]⟩

/-- A good reduction has a fibre contact exactly when this single norm vanishes. -/
theorem fibre_product_zero {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {x y ω : K} (hx0 : x ≠ 0) (hx : x^n = y) (hw : IsPrimitiveRoot ω n)
    (F : K → K) :
    (∏ j ∈ Finset.range n, F (x * ω^j)) = 0 ↔ ∃ z, z^n = y ∧ F z = 0 := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨_,twist_in_fibre hx hw.pow_eq_one,hj⟩
  · rintro ⟨z,hz,hF⟩
    obtain ⟨j,hj,rfl⟩ := all_fibre_roots hx0 hx hz hw
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) hF

/-- Tame conductor 3 collapses to this two-component multiplication. -/
theorem tame_quadratic {R : Type*} [CommRing R] (u v w : R)
    (hw : w^2+w+1=0) :
    (u+v*w)*(u+v*(-1-w))=u^2-u*v+v^2 := by
  calc
    _ = u^2-u*v+v^2 - v^2*(w^2+w+1) := by ring
    _ = _ := by rw [hw, mul_zero, sub_zero]

/-- A square truncated gcd cannot cancel an odd residual valuation
by an odd valuation in a single upper fibre. -/
theorem parity_cap (a b : ℕ) (ha : a % 2 = 1)
    (h : min a b % 2 = 0) : b % 2 = 0 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, ha] at h
    omega
  · simpa [min_eq_right hba] using h

/-- Even truncated depths in every complementary fibre leave the lower
odd depth uncancelled in the entire product. -/
theorem odd_survives_all_caps (a : ℕ) (ds : List ℕ) (ha : a % 2 = 1)
    (hs : ∀ d ∈ ds, min a d % 2 = 0) : (a + ds.sum) % 2 = 1 := by
  induction ds with
  | nil => simpa
  | cons d rest ih =>
    have hd := parity_cap a d ha (hs d (by simp))
    have hr := ih (fun x hx => hs x (by simp [hx]))
    simp only [List.sum_cons]
    omega

end Yamamura.Research.Aligned237Lift
