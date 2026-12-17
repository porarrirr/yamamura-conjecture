module

public import Yamamura.Research.OddSquareCriterion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime

/-! # Inverse exponents in the second band

Test the sign at a negative exponent -A by clearing its denominator.
For p congruent to 3 modulo 8 the sign at -1 is automatic. Keep
the full prime powers of each period. In particular a repeated factor
of (p-1)/2 is allowed, and its cost is incurred only at a missing power.
-/

@[expose] public section
namespace Yamamura.Research.OddSquare.InverseSplitPeriod

open Finset

def Negative (p A : ℕ) : Prop :=
  ¬ IsSquare (3 * (-2)^A * ((-2)^A - 1) : ZMod p)

theorem detects {m p A : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h8 : p % 8 = 3)
    (ho : m % 2 = 1) (hs : Negative p A)
    (he : ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e) (hd : (p-1)/2 ∣ m^2+A) :
    Detects m p := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨z,hz⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr (.inr h8)
  have hz0 : z ≠ 0 := by
    intro hzero
    simp [hzero, h2] at hz
  have hperiod : (-2 : ZMod p)^((p-1)/2) = 1 := by
    rw [hz, ← sq, ← pow_mul, show 2*((p-1)/2) = p-1 by omega,
      ZMod.pow_card_sub_one_eq_one hz0]
  have hinv : -(2 : ZMod p)^(m^2) * (-2)^A = 1 := by
    obtain ⟨t,ht⟩ := hd
    have hodd : Odd (m^2) := (Nat.odd_iff.mpr ho).pow
    rw [← hodd.neg_pow, ← pow_add, ht, pow_mul, hperiod, one_pow]
  refine ⟨hp,h5,he,?_⟩
  rintro ⟨x,hx⟩
  apply hs
  refine ⟨x*(-2)^A, ?_⟩
  calc
    _ = (3 : ZMod p) * (-2)^A * ((-2)^A - (-(2 : ZMod p)^(m^2) * (-2)^A)) := by
      rw [hinv]
    _ = ((3 : ZMod p) * (2^(m^2)+1)) * ((-2)^A*(-2)^A) := by ring
    _ = _ := by rw [hx]; ring

theorem negative_one {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h8 : p % 8 = 3) :
    Negative p 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rintro ⟨x,hx⟩
  have hsq : IsSquare (2 : ZMod p) := by
    refine ⟨x / 3, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h3 h3), ← hx]
    ring
  have h := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mp hsq
  omega

/-- One maximal power for each prime in a period. -/
def powers (d : ℕ) : Finset ℕ :=
  d.primeFactors.image fun q => q ^ d.factorization q

theorem covers {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0)
    (h : ∀ a ∈ powers d, a ∣ n) : d ∣ n := by
  rw [← Nat.factorization_le_iff_dvd hd hn, Finsupp.le_def]
  intro q
  by_cases hq : q ∈ d.primeFactors
  · apply ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hn).mp
    exact h _ (mem_image_of_mem _ hq)
  · have hz : d.factorization q = 0 := by
      by_contra hne
      exact hq (Finsupp.mem_support_iff.mpr hne)
    simp [hz]

/-- The total weight lost is bounded by the combined costs of the
missing prime powers, including all failures of the inverse congruence. -/
theorem mass {m A : ℕ} (ho : m % 2 = 1)
    (P Q : Finset ℕ) (weight cost : ℕ → ℝ)
    (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e)
    (hs : ∀ p ∈ P, p % 8 = 3 ∧ Negative p A)
    (hd : ∀ p ∈ P, powers ((p-1)/2) ⊆ Q)
    (hw : ∀ p ∈ P, 0 ≤ weight p)
    (hc : ∀ q ∈ Q, (∑ p ∈ P, if q ∈ powers ((p-1)/2) then weight p else 0) ≤ cost q) :
    ∃ S ⊆ P, (∀ p ∈ S, Detects m p) ∧
      (∑ p ∈ P, weight p) ≤ (∑ p ∈ S, weight p) +
        ∑ q ∈ Q.filter (fun q => ¬ q ∣ m^2+A), cost q := by
  let E := Q.filter (fun q => ¬ q ∣ m^2+A)
  let S := P.filter (fun p => (p-1)/2 ∣ m^2+A)
  refine ⟨S, filter_subset _ _, ?_, ?_⟩
  · intro p h
    obtain ⟨hP,hv⟩ := mem_filter.mp h
    obtain ⟨hpr,h5,he⟩ := hp p hP
    exact detects hpr h5 (hs p hP).1 ho (hs p hP).2 he hv
  · have hsum : (∑ p ∈ S, weight p) = ∑ p ∈ P, if (p-1)/2 ∣ m^2+A then weight p else 0 :=
      sum_filter _ _
    rw [hsum]
    calc
      _ ≤ ∑ p ∈ P, ((if (p-1)/2 ∣ m^2+A then weight p else 0) +
          ∑ q ∈ E, if q ∈ powers ((p-1)/2) then weight p else 0) := by
        apply sum_le_sum
        intro p hP
        have hpos (q : ℕ) (_ : q ∈ E) :
            (0 : ℝ) ≤ if q ∈ powers ((p-1)/2) then weight p else 0 := by
          split <;> simp [hw p hP]
        split
        · exact le_add_of_nonneg_right (sum_nonneg hpos)
        next hmiss =>
          rw [zero_add]
          have hex : ∃ q ∈ powers ((p-1)/2), ¬ q ∣ m^2+A := by
            by_contra! hall
            have h5 := (hp p hP).2.1
            have hm : 0 < m := by omega
            exact hmiss (covers (by omega) (by positivity) hall)
          obtain ⟨q,hq,hnot⟩ := hex
          have hqE : q ∈ E := mem_filter.mpr ⟨hd p hP hq,hnot⟩
          exact (ite_eq_left hq).symm.le.trans (single_le_sum hpos hqE)
      _ ≤ _ := by
        rw [sum_add_distrib, sum_comm (s := P) (t := E)]
        exact add_le_add le_rfl (sum_le_sum fun q hq => hc q (mem_filter.mp hq).1)

/-- A positive remaining weight selects a single prime working for
every ramification height, including the original degree. -/
theorem towers {m A : ℕ} (ho : m % 2 = 1)
    (P Q : Finset ℕ) (weight cost : ℕ → ℝ)
    (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e)
    (hs : ∀ p ∈ P, p % 8 = 3 ∧ Negative p A)
    (hd : ∀ p ∈ P, powers ((p-1)/2) ⊆ Q)
    (hw : ∀ p ∈ P, 0 ≤ weight p)
    (hc : ∀ q ∈ Q, (∑ p ∈ P, if q ∈ powers ((p-1)/2) then weight p else 0) ≤ cost q)
    (hgap : (∑ q ∈ Q.filter (fun q => ¬ q ∣ m^2+A), cost q) < ∑ p ∈ P, weight p) :
    ∃ p ∈ P, Detects m p ∧ ∀ a : ℕ,
      ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
      Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  obtain ⟨S,hS,hdet,hbound⟩ := mass ho P Q weight cost hp hs hd hw hc
  have hne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty, zero_add] at hbound
    exact hgap.not_ge hbound
  obtain ⟨p,hpS⟩ := hne
  exact ⟨p,hS hpS,hdet p hpS,(hdet p hpS).tower ho⟩

/-- Here (p-1)/2 = 5³ · 13. The exponent congruence uses all three
copies of 5, and the same prime also works at every positive height. -/
theorem example_tower (a : ℕ) :
    ¬ IsSquare (truncatedLog ((14947057*3251^a)^2)).discr ∧
    Nonempty ((truncatedLog ((14947057*3251^a)^2)).Gal ≃*
      Equiv.Perm (Fin ((14947057*3251^a)^2))) := by
  have hp : Nat.Prime 3251 := by norm_num
  have h : Detects 14947057 3251 :=
    detects hp (by decide) (by decide) (by decide) (negative_one hp (by decide) (by decide))
      ⟨4, by decide, by decide, by decide⟩ (by decide)
  exact h.tower (by decide) a

end Yamamura.Research.OddSquare.InverseSplitPeriod
