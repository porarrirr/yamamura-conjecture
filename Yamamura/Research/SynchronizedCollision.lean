import Mathlib

namespace Yamamura.Research.SynchronizedCollision

theorem pair_resultant_identity {R : Type*} [CommRing R]
    (a b c h : R) :
    (a-c)*(a-h)*(b-c)*(b-h) =
      (a*b-c*h)^2 - (a+b)*(a+b-c-h)*(a*b-c*h) +
        a*b*(a+b-c-h)^2 := by
  ring

theorem synchronized_dvd_iff {R : Type*} [CommRing R]
    (k D E T B : R) (hD : k ∣ D) :
    (k ∣ D^2 - T*E*D + B*E^2) ↔ k ∣ B*E^2 := by
  obtain ⟨u, hu⟩ := hD
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v - k*u^2 + T*E*u, ?_⟩
    rw [hu] at hv
    linear_combination hv
  · rintro ⟨v, hv⟩
    refine ⟨k*u^2 - T*E*u + v, ?_⟩
    rw [hu, hv]
    ring

theorem synchronized_zero_iff {R : Type*} [Field R]
    (a b c h : R) :
    (a*b = c*h ∧ (a-c)*(a-h)*(b-c)*(b-h) = 0) ↔
      (a*b = 0 ∧ c*h = 0) ∨
      (a*b = c*h ∧ a+b = c+h) := by
  constructor
  · rintro ⟨hB, hC⟩
    rw [pair_resultant_identity] at hC
    have hD : a*b-c*h = 0 := sub_eq_zero.mpr hB
    rw [hD] at hC
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero,
      zero_add] at hC
    rcases mul_eq_zero.mp hC with hz | hz
    · exact Or.inl ⟨hz, hB.symm.trans hz⟩
    · have he : a+b-c-h = 0 := by
        by_contra hne
        exact (pow_ne_zero 2 hne) hz
      exact Or.inr ⟨hB, by linear_combination he⟩
  · rintro (⟨ha, hc⟩ | ⟨hB, hT⟩)
    · refine ⟨ha.trans hc.symm, ?_⟩
      rw [pair_resultant_identity, ha, hc]
      ring
    · refine ⟨hB, ?_⟩
      have hD : a*b-c*h = 0 := sub_eq_zero.mpr hB
      have hE : a+b-c-h = 0 := by linear_combination hT
      rw [pair_resultant_identity, hD, hE]
      ring

theorem projective_product_identity {R : Type*} [CommRing R]
    (a b c h : R) :
    (a*h-c*b)*(a*c-h*b) =
      a*b*(a+b-c-h)*(a+b+c+h) - (a*b-c*h)*(a+b)^2 := by
  ring


/-- Exact hard dimensions of the surviving actual collision control. -/
theorem collision_hard_dimensions :
    3579 ^ 2 = 12809241 ∧
    3 * 2 ^ 22 ≤ 12809241 ∧ 12809241 < 7 * 2 ^ 21 := by
  exact ⟨rfl, by decide, by decide⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    17764 + 8 + 6 + 17764 = 35542 := by
  rfl

end Yamamura.Research.SynchronizedCollision
