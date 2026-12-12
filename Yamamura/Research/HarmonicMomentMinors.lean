import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

namespace Yamamura.Research.HarmonicMomentMinors

open scoped BigOperators

/-- At a strict gap, a competitor which misses a minimal entry pays
strictly more; this is the arithmetic part of the unique least summand. -/
theorem cost_strict {m : ℕ} (a b : Fin m → ℕ)
    (h : ∀ i, a i ≤ b i) (i : Fin m) (hi : a i < b i) :
    (∑ j, a j) < ∑ j, b j :=
  Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hi⟩

/-- A convex minorant cannot rise above the chord through two exact breakpoints. -/
theorem chord_bound (l r x vl vr wl wr : ℚ)
    (hl : vl ≤ wl) (hr : vr ≤ wr) (hx : l ≤ x) (hy : x ≤ r) :
    (r - x) * vl + (x - l) * vr ≤ (r - x) * wl + (x - l) * wr :=
  add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hy))
    (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hx))

def bit (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

def evenSign (a : ℕ) : ℤ := 1 - 2 * bit (a % 2 = 1)

private theorem joint_small :
    ∀ a b : Fin 4,
      8 * bit (a.val % 2 = 1 ∧ b.val % 2 = 1 ∧ (a.val + 3*b.val) % 4 = 2)
        = 4 * bit ((a.val + 3*b.val) % 4 = 2) - evenSign a.val - evenSign b.val
          + 2 * (bit ((a.val+b.val) % 4 = 0) - bit ((a.val+b.val) % 4 = 2)) := by
  decide

/-- Four marginal histograms suffice for the joint odd/odd gap-two count. -/
theorem joint_count_row (a b : ℕ) :
    8 * bit (a % 2 = 1 ∧ b % 2 = 1 ∧ (a + 3*b) % 4 = 2)
      = 4 * bit ((a + 3*b) % 4 = 2) - evenSign a - evenSign b
        + 2 * (bit ((a+b) % 4 = 0) - bit ((a+b) % 4 = 2)) := by
  let u : Fin 4 := ⟨a % 4, Nat.mod_lt _ (by decide)⟩
  let v : Fin 4 := ⟨b % 4, Nat.mod_lt _ (by decide)⟩
  have h₁ : u.val % 2 = a % 2 := by dsimp [u]; omega
  have h₂ : v.val % 2 = b % 2 := by dsimp [v]; omega
  have h₃ : (u.val + 3*v.val) % 4 = (a+3*b) % 4 := by dsimp [u,v]; omega
  have h₄ : (u.val+v.val) % 4 = (a+b) % 4 := by dsimp [u,v]; omega
  simpa only [evenSign, h₁, h₂, h₃, h₄] using joint_small u v

end Yamamura.Research.HarmonicMomentMinors
