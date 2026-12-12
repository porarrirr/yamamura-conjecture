module

public import Mathlib.Tactic.Ring
public import Mathlib.Data.Int.Basic

@[expose] public section

namespace Yamamura.Research.DyadicCollisionLift

/-- Newton doubles inverse precision in any commutative quotient ring. -/
theorem newton_error {R : Type*} [CommRing R] (a b : R) :
    1 - a * (b + b * (1 - a * b)) = (1 - a * b)^2 := by ring

/-- If the current error is a multiple of the precision, the updated error is a multiple
of its square. This applies in the cyclic ring as well as in the critical algebra. -/
theorem doubles_precision {R : Type*} [CommRing R] (a b m : R)
    (h : m ∣ 1 - a*b) : m^2 ∣ 1 - a * (b + b * (1 - a * b)) := by
  rw [newton_error]
  obtain ⟨c, hc⟩ := h
  exact ⟨c^2, by rw [hc]; ring⟩

/-- A sufficiently wide centered residue interval identifies its integer representative. -/
theorem centered_unique (M B x y : ℤ) (hM : 2*B < M)
    (hxL : -B ≤ x) (hxU : x ≤ B) (hyL : -B ≤ y) (hyU : y ≤ B)
    (h : M ∣ x-y) : x = y := by
  obtain ⟨k, hk⟩ := h
  have hm : 0 < M := by omega
  rcases lt_trichotomy k 0 with hn | he | hp
  · have ht : M*k ≤ M*(-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · simp [he] at hk
    omega
  · have ht : M*1 ≤ M*k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

end Yamamura.Research.DyadicCollisionLift
