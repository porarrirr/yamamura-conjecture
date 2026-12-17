module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Ring.Abs

/-! # Reflecting a quadratic-exponent factor in a mixed second-band sign -/

public section
namespace Yamamura.Research.ShortMixedLayers

/-- For the component of order four, reflecting a nonzero variable cannot
identify roots of the positive and negative exponent factors. -/
theorem disjoint_roots {K : Type*} [Field K] {A Y : K}
    (hA : A ^ 2 = -1) (hne : (-1 : K) ≠ 1) (hY : Y ≠ 0)
    {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (h₁ : (A * Y) ^ a = -1) (h₂ : (A / Y) ^ b = -1) : False := by
  have hp : A * Y * (A / Y) = -1 := by
    rw [mul_assoc, mul_div_cancel₀ _ hY, ← sq, hA]
  have hu : (A * Y) ^ (a * b) = -1 := by
    rw [pow_mul, h₁, hb.neg_one_pow]
  have hv : (A / Y) ^ (a * b) = -1 := by
    rw [Nat.mul_comm, pow_mul, h₂, ha.neg_one_pow]
  apply hne
  calc
    (-1 : K) = (A * Y * (A / Y)) ^ (a * b) := by rw [hp, (ha.mul hb).neg_one_pow]
    _ = 1 := by rw [mul_pow, hu, hv, neg_mul_neg, one_mul]

private theorem sign_pair {a b c : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    |a * c + b * c| ≤ 1 + a * b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> decide

/-- Take the permutation to be negation and the second factor to depend on
the square of the input. This estimate only uses its invariance, even when
the modulus is composite. -/
theorem mixed_sum_bound {α : Type*} [Fintype α] (e : α ≃ α) (F G : α → ℤ)
    (hF : ∀ y, F y = 1 ∨ F y = -1) (hG : ∀ y, G y = 1 ∨ G y = -1)
    (he : ∀ y, G (e y) = G y) :
    2 * |∑ y, F y * G y| ≤ (Fintype.card α : ℤ) + ∑ y, F y * F (e y) := by
  have hs : (∑ y, F (e y) * G y) = ∑ y, F y * G y :=
    Fintype.sum_equiv e _ _ (fun y => by rw [he])
  calc
    2 * |∑ y, F y * G y| = |∑ y, (F y * G y + F (e y) * G y)| := by
      rw [Finset.sum_add_distrib, hs, ← two_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    _ ≤ ∑ y, |F y * G y + F (e y) * G y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, (1 + F y * F (e y)) :=
      Finset.sum_le_sum (fun y _ => sign_pair (hF y) (hF (e y)) (hG y))
    _ = _ := by simp [Finset.sum_add_distrib]

end Yamamura.Research.ShortMixedLayers
