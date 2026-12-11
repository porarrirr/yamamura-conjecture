module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.GlobalSelectorDensity

open scoped BigOperators

@[expose] def g23 (n : ℕ) : ZMod 23 := ∑ i ∈ Finset.range n, (-2 : ZMod 23)^i

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem g23_period (n : ℕ) : g23 n = g23 (n % 22) := by
  have hr : (-2 : ZMod 23)^22 = 1 := by decide
  have h₁ := geom_sum_mul (-2 : ZMod 23) n
  have h₂ := geom_sum_mul (-2 : ZMod 23) (n % 22)
  rw [pow_eq_pow_mod n hr] at h₁
  exact mul_right_cancel₀ (by decide : (-2 : ZMod 23) - 1 ≠ 0) (h₁.trans h₂.symm)

abbrev negative23 (r : ℕ) : Prop := r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 7 ∨ r = 8 ∨ r = 9

private theorem finite23 :
    ∀ q : Fin 22, q.val % 2 = 1 → q.val % 11 ≠ 0 →
      ((g23 (q.val^2 % 22))^11 = -1 ↔ negative23 (q.val % 11)) := by
  decide

/-- Exact new Band-2 sign for the twenty-three-adic witness. -/
theorem band_two_sign23 {q : ℕ} (hodd : q%2=1) (h11 : q%11 ≠ 0) :
    (g23 (q^2))^11 = -1 ↔ negative23 (q % 11) := by
  have hhodd : (q%22)%2 = 1 := by omega
  have hh11 : (q%22)%11 ≠ 0 := by omega
  have hk : (q%22)%11 = q%11 := by omega
  have hp : (q%22)^2 % 22 = q^2 % 22 := by
    exact (Nat.pow_mod q 2 22 |>.symm)
  rw [g23_period, ← hp, ← hk]
  exact finite23 ⟨q%22, Nat.mod_lt _ (by decide)⟩ hhodd hh11

theorem band_two_density23 :
    ((Finset.range 11).filter negative23).card = 6 := by decide

/-- Enclosure error bound in a finite resonance exclusion. -/
theorem excluded_resonance {a b c α β x y e : ℝ}
    (hα : |x - α| ≤ e) (hβ : |y - β| ≤ e)
    (hgap : (|a| + |b|) * e < |a*x + b*y - c|) :
    a*α + b*β ≠ c := by
  intro h
  have heq : a*x + b*y - c = a*(x-α) + b*(y-β) := by rw [← h]; ring
  have hb : |a*x + b*y - c| ≤ (|a| + |b|) * e := by
    rw [heq]
    calc
      _ ≤ |a*(x-α)| + |b*(y-β)| := abs_add_le _ _
      _ = |a| * |x-α| + |b| * |y-β| := by rw [abs_mul, abs_mul]
      _ ≤ (|a| + |b|)*e := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hα (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hβ (abs_nonneg _))
  linarith

/-- The pointwise lower bound uses only pair intersections, even if a
short three-way relation happened to exist. -/
theorem pairwise_inclusion_exclusion (P Q R : Prop)
    [Decidable P] [Decidable Q] [Decidable R] :
    (if P then 1 else 0 : ℤ) + (if Q then 1 else 0) + (if R then 1 else 0)
      - (if P ∧ Q then 1 else 0) - (if P ∧ R then 1 else 0)
      - (if Q ∧ R then 1 else 0) ≤ (if P ∨ Q ∨ R then 1 else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp [hp,hq,hr]

/-- Rational margins feeding the reported 35% and 12% lower bounds. -/
theorem global_density_margins :
    (35/100 : ℚ) < 35199/100000 ∧
    (12/100 : ℚ) < 35199/100000 - (19125/100000)*(120912/100000) ∧
    (11/100 : ℚ) < 35199/100000 - (19881/100000)*(120912/100000) := by
  norm_num

/-- A quadratic lower bound for the event that some selector fired. -/
theorem event_lower_of_moments (N : ℕ) (a : ℝ) :
    2*a*(N : ℝ) - a^2*(N : ℝ)^2 ≤ (if 0 < N then 1 else 0) := by
  by_cases h : 0 < N
  · simp only [ite_eq_left h]
    nlinarith [sq_nonneg (1 - a*(N : ℝ))]
  · have hz : N=0 := by omega
    simp [hz]

theorem moment_margins :
    (76/100 : ℚ) < (36/100)*(4223/1000) - (18/100)^2*(2335/100) ∧
    (74/100 : ℚ) < (36/100)*(40636/10000) - (18/100)^2*(22068/1000) := by
  norm_num

end Yamamura.Research.GlobalSelectorDensity
