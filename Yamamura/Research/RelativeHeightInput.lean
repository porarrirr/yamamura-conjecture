module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.RelativeHeightInput

/-- Depth monotonicity: divisibility at depth `b` implies divisibility at every
shallower depth `a ≤ b`. This is the `mod q^6 → mod q^5` reduction input. -/
public theorem dvd_pow_of_le {q x : ℕ} {a b : ℕ} (h : a ≤ b) (hd : q ^ b ∣ x) :
    q ^ a ∣ x :=
  dvd_trans (pow_dvd_pow q h) hd

/-- A nonzero multiple of `m` is at least `m`: the arithmetic input behind the
pointwise height cut `max(V, U^q) > q^{10} · g`. -/
public theorem le_of_dvd_ne_zero {m d : ℕ} (hd0 : d ≠ 0) (h : m ∣ d) :
    m ≤ d :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h

/-- Congruent values that are unequal differ by a nonzero multiple of the
modulus: the height input for the reduced-ratio gap. -/
public theorem le_abs_sub_of_modEq_ne {m a b : ℤ} (hm : 0 < m)
    (hcong : a % m = b % m) (hne : a ≠ b) :
    m ≤ |a - b| := by
  have hdvd : m ∣ a - b := by
    have h := Int.modEq_iff_dvd.mp hcong
    have h2 : m ∣ -(b - a) := dvd_neg.mpr h
    rw [neg_sub] at h2
    exact h2
  rcases hdvd with ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hk
    exact hne (sub_eq_zero.mp hk)
  have hmk : |a - b| = m * |k| := by
    rw [hk, abs_mul]
    congr 1
    exact abs_of_pos hm
  have hk1 : 1 ≤ |k| := Int.add_one_le_iff.mpr (abs_pos.mpr hk0)
  rw [hmk]
  calc m = m * 1 := (mul_one m).symm
    _ ≤ m * |k| := by
        apply mul_le_mul_of_nonneg_left hk1 hm.le

/-- The tenth-power depth factors through the sixth: `q^{10} = q^6 · q^4`. -/
public theorem pow_ten_factorization (q : ℕ) :
    q ^ 10 = q ^ 6 * q ^ 4 ∧ q ^ 6 = q ^ 3 * q ^ 3 ∧ q ^ 5 * q = q ^ 6 := by
  exact ⟨by ring, by ring, by ring⟩

end Yamamura.Research.RelativeHeightInput
