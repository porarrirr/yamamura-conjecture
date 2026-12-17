module

public import Yamamura.Research.TruncatedLogConductorProduct
import Yamamura.Research.ActualBinaryResultant
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Two orders and their least common multiple in the actual product -/

@[expose] public section
namespace Yamamura.Research.OddTripleDigits

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct

/-- The local calculation must account for every divisor. The hypothesis
retains even contributions, including those at indices divisible by p. -/
def LocalTable (n p a b : ℕ) (extra : ℕ → ℕ) : Prop :=
  ∀ d ∈ n.divisors.erase 1,
    ((cyclotomic d ℤ).resultant (integralPoly n (denominator n))).natAbs.factorization p =
      (if d = a then 1 else 0) + (if d = b then 1 else 0) +
      (if d = Nat.lcm a b then 1 else 0) + 2 * extra d

variable {n p a b : ℕ} {extra : ℕ → ℕ}

theorem value (hn : 2 ≤ n) (ha : 1 < a) (hb : 1 < b) (ht : LocalTable n p a b extra) :
    (conductorProduct n).natAbs.factorization p =
      (if a ∣ n then 1 else 0) + (if b ∣ n then 1 else 0) +
      (if a ∣ n ∧ b ∣ n then 1 else 0) + 2 * ∑ d ∈ n.divisors.erase 1, extra d := by
  have hn0 : n ≠ 0 := by omega
  have hc : 1 < Nat.lcm a b := ha.trans_le
    (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left a b))
  have he (k : ℕ) (hk : 1 < k) :
      (∑ d ∈ n.divisors.erase 1, if d = k then (1 : ℕ) else 0) =
        if k ∣ n then 1 else 0 := by
    simp [Nat.mem_divisors, hn0, ne_of_gt hk]
  have hl : Nat.lcm a b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨(Nat.dvd_lcm_left a b).trans h, (Nat.dvd_lcm_right a b).trans h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  have hz (d : ℕ) (hd : d ∈ n.divisors.erase 1) :
      ((cyclotomic d ℤ).resultant (integralPoly n (denominator n))).natAbs ≠ 0 := by
    obtain ⟨hne, hd'⟩ := Finset.mem_erase.mp hd
    have hp := Nat.pos_of_mem_divisors hd'
    exact Int.natAbs_ne_zero.mpr (nonzero_actual_resultant n d hn (by omega))
  rw [conductorProduct, Int.natAbs_prod, Nat.factorization_prod hz, Finsupp.finsetSum_apply]
  unfold LocalTable at ht
  rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, he a ha, he b hb, he _ hc]
  simp only [hl]

/-- A third occurrence restores an odd valuation when both basic orders occur. -/
theorem nonsquare {m : ℕ} (hn : n = m * m) (hm : Odd m) (hn2 : 2 ≤ n)
    (ha : 1 < a) (hb : 1 < b) (ht : LocalTable n p a b extra)
    (hit : a ∣ n ∨ b ∣ n) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  apply discr_not_isSquare_of_odd_conductorProduct (p := p) hn hm
  rw [value hn2 ha hb ht]
  refine Odd.add_even ?_ (even_two_mul _)
  by_cases h₁ : a ∣ n
  · by_cases h₂ : b ∣ n
    · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left ⟨h₁, h₂⟩]
      exact ⟨1, rfl⟩
    · rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right (fun h => h₂ h.2)]
      exact ⟨0, rfl⟩
  · rw [ite_eq_right h₁, ite_eq_left (hit.resolve_left h₁), ite_eq_right (fun h => h₁ h.1)]
    exact ⟨0, rfl⟩

end Yamamura.Research.OddTripleDigits
