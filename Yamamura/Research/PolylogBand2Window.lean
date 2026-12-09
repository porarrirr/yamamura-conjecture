import Mathlib

/-! Exact arithmetic certificates for the polylogarithmic Band-2 window controls.
The short-interval prime-number input, centered large sieve, and actual
discriminant bridge remain mathematical obligations. -/

namespace Yamamura.Research.PolylogBand2Window

/-- Exact Band-2 window membership for representative actual roots. -/
theorem representative_band2_windows :
    2 * 509 ≤ 37 ^ 2 ∧ 37 ^ 2 < 3 * 509 ∧
    2 * 509 ≤ 39 ^ 2 ∧ 39 ^ 2 < 3 * 509 ∧
    2 * 521 ≤ 37 ^ 2 ∧ 37 ^ 2 < 3 * 521 ∧
    2 * 521 ≤ 39 ^ 2 ∧ 39 ^ 2 < 3 * 521 := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Exact product of the small coprime CRT periods. -/
theorem crt_period_dimensions :
    5 * 7 * 11 * 13 = 5005 ∧
    Nat.Coprime 5 7 ∧ Nat.Coprime 5 11 ∧ Nat.Coprime 5 13 ∧
    Nat.Coprime 7 11 ∧ Nat.Coprime 7 13 ∧ Nat.Coprime 11 13 := by
  exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact rational spacing comparison used by the ordered CRT frequency list. -/
theorem reduced_frequency_spacing_examples :
    1 * 7 - 1 * 5 = 2 ∧
    1 * 11 - 1 * 7 = 4 ∧
    Nat.gcd 1 5 = 1 ∧ Nat.gcd 1 7 = 1 ∧ Nat.gcd 1 11 = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact integer Brun–Titchmarsh mass coefficient controls. -/
theorem interval_mass_constant_controls :
    498 * 1000 < 960 * 1000 - 2000 * 102 ∧
    498 * 1000 < 499 * 1000 ∧
    800 * 1000 < 999 * 1000 ∧
    755 * 1000 < 999 * 1000 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact replay dimensions of the committed checker. -/
theorem replay_dimensions :
    18 + 107712 + 116 + 275275 + 134 + 2092 + 4 = 385351 := by
  rfl

end Yamamura.Research.PolylogBand2Window
