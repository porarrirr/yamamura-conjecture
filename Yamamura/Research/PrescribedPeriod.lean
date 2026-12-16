module

public import Yamamura.Research.OddSquareCriterion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # A weighted period test for a prescribed odd root

The period at p may be any squarefree exponent killing 2 modulo p.
For each prime factor of a period, bound the total weight of all tests
using it. Only factors missing from the degree difference incur a cost.
-/

public section
namespace Yamamura.Research.PeriodRank

open Finset OddSquare

/-- If the total cost of the missing primes is less than the mass at
a nonsquare seed, a test survives on this very root. It continues to
work on the entire tower at the selected prime. -/
theorem prescribed {m t : ℕ} (ho : m % 2 = 1) (ht : t ≤ m^2)
    (P Q : Finset ℕ) (d : ℕ → ℕ) (w cost : ℕ → ℝ)
    (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e)
    (hs : ∀ p ∈ P, ¬ IsSquare (3 * (2^t + 1) : ZMod p))
    (hd : ∀ p ∈ P, Squarefree (d p) ∧ (d p).primeFactors ⊆ Q ∧
      (2 : ZMod p)^(d p) = 1)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hcost : ∀ q ∈ Q, (∑ p ∈ P, if q ∈ (d p).primeFactors then w p else 0) ≤ cost q)
    (hgap : (∑ q ∈ Q.filter (fun q => ¬ q ∣ m^2 - t), cost q) < ∑ p ∈ P, w p) :
    ∃ p ∈ P, Detects m p ∧ ∀ a : ℕ,
      ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
      Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  let E := Q.filter (fun q => ¬ q ∣ m^2 - t)
  have hex : ∃ p ∈ P, d p ∣ m^2 - t := by
    by_contra! hfail
    apply hgap.not_ge
    calc
      (∑ p ∈ P, w p) ≤
          ∑ p ∈ P, ∑ q ∈ E, if q ∈ (d p).primeFactors then w p else 0 := by
        apply sum_le_sum
        intro p h
        have hm : m^2 - t ≠ 0 := fun he => hfail p h (he.symm ▸ dvd_zero _)
        have hmiss : ∃ q ∈ (d p).primeFactors, ¬ q ∣ m^2 - t := by
          by_contra! hall
          apply hfail p h
          have hsub : (d p).primeFactors ⊆ (m^2 - t).primeFactors :=
            fun q hq => Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors hq, hall q hq, hm⟩
          simpa only [Nat.prod_primeFactors_of_squarefree (hd p h).1] using
            (Nat.prod_primeFactors_dvd_iff hm).mpr hsub
        obtain ⟨q, hq, hnot⟩ := hmiss
        have he : q ∈ E := mem_filter.mpr ⟨(hd p h).2.1 hq, hnot⟩
        calc
          w p = (if q ∈ (d p).primeFactors then w p else 0) := (ite_eq_left hq).symm
          _ ≤ _ := single_le_sum (f := fun r => if r ∈ (d p).primeFactors then w p else 0)
            (fun r _ => by split <;> simp [hw p h]) he
      _ = ∑ q ∈ E, ∑ p ∈ P, if q ∈ (d p).primeFactors then w p else 0 := sum_comm
      _ ≤ ∑ q ∈ E, cost q := sum_le_sum fun q hq => hcost q (mem_filter.mp hq).1
  obtain ⟨p, h, k, hk⟩ := hex
  have hpow : (2 : ZMod p)^(m^2) = 2^t := by
    calc
      _ = (2 : ZMod p)^(t + d p * k) := by rw [← hk, Nat.add_sub_of_le ht]
      _ = _ := by rw [pow_add, pow_mul, (hd p h).2.2, one_pow, mul_one]
  have hdet : Detects m p :=
    ⟨(hp p h).1, (hp p h).2.1, (hp p h).2.2, by rw [hpow]; exact hs p h⟩
  exact ⟨p, h, hdet, hdet.tower ho⟩

end Yamamura.Research.PeriodRank
