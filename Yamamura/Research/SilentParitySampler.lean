module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.SilentParitySampler

open scoped BigOperators

/-- An odd number of samples on each orbit preserves the sum of an orbit word. -/
theorem oddFibers_preserve_sum {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (f : A → B) (w : B → ZMod 2)
    (oddFibers : ∀ y : B, (∑ x : A, if f x = y then (1 : ZMod 2) else 0) = 1) :
    (∑ x : A, w (f x)) = ∑ y : B, w y := by
  calc
    (∑ x : A, w (f x)) =
        ∑ x : A, ∑ y : B, if f x = y then w y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [Finset.sum_ite_eq]
    _ = ∑ y : B, ∑ x : A, if f x = y then w y else 0 := Finset.sum_comm
    _ = ∑ y : B, w y := by
      apply Finset.sum_congr rfl
      intro y _
      calc
        (∑ x : A, if f x = y then w y else 0) =
            (∑ x : A, if f x = y then (1 : ZMod 2) else 0) * w y := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          split <;> simp_all
        _ = w y := by rw [oddFibers, one_mul]

/-- One odd sample on each coset forces at least as many samples as cosets. -/
theorem oddFibers_card {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] (f : A → B)
    (oddFibers : ∀ y : B, (∑ x : A, if f x = y then (1 : ZMod 2) else 0) = 1) :
    Fintype.card B ≤ Fintype.card A := by
  apply Fintype.card_le_of_surjective f
  intro y
  by_contra h
  have hh : ∀ x, f x ≠ y := fun x hx => h ⟨x, hx⟩
  simpa [hh] using oddFibers y

/-- Capping by an odd lower valuation cannot hide an odd upper sample
behind an even gcd. If the sample recovers the true parity, the sum is odd. -/
theorem even_capped_odd_full (lower sample upper : ℕ)
    (hl : lower % 2 = 1) (hg : min lower sample % 2 = 0)
    (hs : sample % 2 = upper % 2) : (lower + upper) % 2 = 1 := by
  by_cases h : lower ≤ sample
  · rw [min_eq_left h, hl] at hg
    contradiction
  · have h' : sample ≤ lower := by omega
    rw [min_eq_right h'] at hg
    omega


/-- A single common-probe row cannot exclude two unequal upper masks
whose difference is a unit: their weighted sum may vanish while the
lower sum is any prescribed element. -/
theorem two_site_cancellation {R : Type*} [CommRing R] (a b c : R)
    (h : IsUnit (a - b)) :
    ∃ u v : R, u + v = c ∧ a * u + b * v = 0 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-b * c * ↑(k⁻¹), a * c * ↑(k⁻¹), ?_, ?_⟩
  · calc
      _ = (a - b) * ↑(k⁻¹) * c := by ring
      _ = c := by rw [← hk, Units.mul_inv, one_mul]
  · ring

end Yamamura.Research.SilentParitySampler
