import Mathlib

namespace Yamamura.Research.RamifiedThirdDigit

-- Elementary coefficient identities only. The unramified and wild local
-- field arguments in the companion strategy are not formalized here.
theorem second_digit {K : Type*} [Field K] (b : K)
    (hb : b ≠ 0) (h2 : (2 : K) ≠ 0) :
    (b * (b - 1) / 2) / b^2 = (1 - 1/b) / 2 := by
  field_simp [hb, h2]

theorem third_digit {K : Type*} [Field K] (b : K)
    (hb : b ≠ 0) (h6 : (6 : K) ≠ 0) :
    (b * (b - 1) * (b - 2) / 6) / b^2 =
      (b - 3 + 2/b) / 6 := by
  field_simp [hb, h6]
  ring

theorem second_nonzero {K : Type*} [Field K] (H S : K)
    (hH : H = 0) (hS : S ≠ 0) (h2 : (2 : K) ≠ 0) :
    (S - H) / 2 ≠ 0 := by
  rw [hH, sub_zero]
  exact div_ne_zero hS h2

theorem third_nonzero {K : Type*} [Field K] (H S J : K)
    (hH : H = 0) (hS : S = 0) (hJ : J ≠ 0)
    (h6 : (6 : K) ≠ 0) :
    (J - 3*S + 2*H) / 6 ≠ 0 := by
  rw [hH, hS]
  simpa using div_ne_zero hJ h6

theorem wild_deep_parity (f T phi lam q : ℕ)
    (he : phi % 2 = 0) (ho : q % 2 = 1) :
    (f * (phi*T + lam*q)) % 2 = (f*lam) % 2 := by
  simp [Nat.mul_mod, Nat.add_mod, he, ho]


/-- Exact hard tower-control dimensions. -/
theorem tower_control_dimensions :
    111 ^ 2 = 12321 ∧
    3 * 2 ^ 12 ≤ 12321 ∧ 12321 < 7 * 2 ^ 11 ∧
    37 ^ 2 = 1369 ∧ 12321 % 37 = 0 ∧ 26 ^ 3 % 37 = 1 := by
  exact ⟨rfl, by decide, by decide, rfl, rfl, rfl⟩

/-- Exact replay dimensions. -/
theorem replay_dimensions :
    10 + 78 + 12 + 4 = 104 := by
  rfl

end Yamamura.Research.RamifiedThirdDigit
