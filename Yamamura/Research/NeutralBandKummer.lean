module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Yamamura.Research.NeutralBandKummer

/-- A residue-degree prime power in the upper half is itself the leading power. -/
theorem topPower {p f n : ℕ} (hp : 2 ≤ p)
    (hlo : p ^ f ≤ n) (hhi : n < 2 * p ^ f) :
    p ^ f ≤ n ∧ n < p ^ (f + 1) := by
  refine ⟨hlo, lt_of_lt_of_le hhi ?_⟩
  rw [pow_succ]
  simpa only [Nat.mul_comm 2 (p ^ f)] using Nat.mul_le_mul_left (p ^ f) hp

/-- An even aggregate scalar exponent disappears from the squareclass. -/
theorem evenScalar {K : Type*} [CommGroup K] (c x : K) (k : ℕ)
    (hx : IsSquare x) : IsSquare (c ^ (2 * k) * x) := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨c ^ k * y, ?_⟩
  rw [Nat.mul_comm, pow_mul, pow_two]
  ac_rfl

/-- A quotient of two values which have the same normalized scalar class is square. -/
theorem ratioOfNeutral {K : Type*} [CommGroup K] (a b c : K)
    (ha : IsSquare (a / c)) (hb : IsSquare (b / c)) : IsSquare (a / b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have h : a / b = (a / c) / (b / c) := by
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [h, hu, hv]
  exact ⟨u / v, by simp only [div_eq_mul_inv, mul_inv_rev]; ac_rfl⟩

/-- Local Kummer support after rotating the labels is the parity difference,
not the sum over all rational labels. -/
theorem zeroColumnIffInvariant {W : Type*} (v : W → ZMod 2) (σ : W → W) :
    (∀ w, v w - v (σ w) = 0) ↔ ∀ w, v w = v (σ w) := by
  simp only [sub_eq_zero]

/-- A nonconstant binary triple has exactly two parity changes in its cycle. -/
theorem cubicChanges (a b c : Fin 2) :
    (if a = b then 0 else 1) + (if b = c then 0 else 1) +
      (if c = a then 0 else 1) = (if a = b ∧ b = c then 0 else 2 : ℕ) := by
  revert a b c
  decide

/-- Two commuting orientation differences annihilate a place fixed
by either involution (the cyclic cubic action also works). -/
theorem doubleDifferenceVanish {W : Type*} (v : W → ZMod 2) (σ τ : W → W)
    (w : W) (hcomm : σ (τ w) = τ (σ w)) (hfix : τ w = w ∨ σ w = w) :
    (v w - v (τ w)) - (v (σ w) - v (τ (σ w))) = 0 := by
  rcases hfix with h | h
  · rw [h, ← hcomm, h]
    simp
  · rw [h]
    simp

/-- Both oriented Q3 words have a nonsquare label quotient modulo 4. -/
theorem twoOrientedWords :
    (∀ x : ZMod 4, x * x ≠ 3) ∧
    (3 : ZMod 4) * 1 = 3 ∧ (7 : ZMod 4) * 5 = 3 := by
  decide

/-- Units in ZMod 8 are their own inverses; the full-inversion difference
is nonconstant in the live row and trivial in the real-silent row. -/
theorem doubleDifferenceRows :
    ((3 : ZMod 8) * 7, (1 : ZMod 8) * 1, (7 : ZMod 8) * 3) = (5, 1, 5) ∧
    ((7 : ZMod 8) * 7, (5 : ZMod 8) * 5, (7 : ZMod 8) * 7) = (1, 1, 1) ∧
    (∀ x : ZMod 8, x * x ≠ 5) := by
  decide

end Yamamura.Research.NeutralBandKummer
