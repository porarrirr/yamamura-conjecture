module

public import Yamamura.Research.OddSquareCriterion
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! # Shifting ternary conductors in the second band -/

public section
namespace Yamamura.Research.TernaryShift

/-- Moving all exponents by the same power of three. The part of
`p - 1` supported at three need only divide the original exponent.
In particular one does not ask three to be a unit modulo `p - 1`. -/
theorem move {p v w c δ : ℕ} [Fact p.Prime] (h : p - 1 = v * w)
    (hv : v ∣ c) (hw : w ∣ 3 ^ δ - 1) (x : ZMod p) (hx : x ≠ 0) :
    x ^ (c * 3 ^ δ) = x ^ c := by
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, hb⟩ := hw
  have hpos : 0 < 3 ^ δ := Nat.pow_pos (by decide)
  have h3 : 3 ^ δ = w * b + 1 := by omega
  have he : v * a * 3 ^ δ = v * a + (p - 1) * (a * b) := by rw [h, h3]; ring
  rw [he, pow_add, pow_mul x (p - 1), ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]

/-- The extra prime seven detects the whole product at the returned degrees,
even if no orientation information is used. -/
theorem seven {m e : ℕ} (hm : 3 ≤ m) (ho : m % 2 = 1) (h3 : 3 ∣ m)
    (he : 0 < e) (hl : 2 * 7 ^ e ≤ m ^ 2) (hu : m ^ 2 < 3 * 7 ^ e) :
    ¬ IsSquare (truncatedLog (m ^ 2)).discr ∧
      Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) := by
  have hd : OddSquare.Detects m 7 := by
    refine ⟨by decide, by decide, ⟨e, he, hl, hu⟩, ?_⟩
    obtain ⟨k, hk⟩ := dvd_pow h3 (by decide : 2 ≠ 0)
    rw [hk, pow_mul, show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow]
    rintro ⟨x, hx⟩
    exact (by decide : ∀ y : ZMod 7, 3 * (1 + 1) ≠ y * y) x hx
  exact ⟨hd.nonsquare ho, (OddSquare.galois_iff hm).mpr (hd.nonsquare ho)⟩

end Yamamura.Research.TernaryShift
