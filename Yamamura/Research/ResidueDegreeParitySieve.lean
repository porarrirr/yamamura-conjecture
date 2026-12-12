module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity

namespace Yamamura.ResidueDegreeParitySieve

open scoped BigOperators

/-- A negative quadratic character detects even order in the full group, not just
in the reduced modulus. -/
public theorem even_orderOf_of_negative {G : Type*} [Monoid G]
    (χ : G →* ℤ) (g : G) (h : χ g = -1) : Even (orderOf g) := by
  have hpow := congrArg χ (pow_orderOf_eq_one g)
  rw [map_pow, map_one, h] at hpow
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  rw [ho.neg_one_pow] at hpow
  exact (by decide : (-1 : ℤ) ≠ 1) hpow

/-- Divisibility by the even residue degree makes the norm valuation even. -/
public theorem even_valuation_of_negative {G : Type*} [Monoid G]
    (χ : G →* ℤ) (g : G) (h : χ g = -1) (v : ℕ)
    (hv : orderOf g ∣ v) : Even v :=
  even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp (even_orderOf_of_negative χ g h)) hv)

/-- One negative aggregate symbol forces a negative-symbol prime of odd valuation. -/
public theorem odd_witness_of_negative_product {P : Type*} (support : Finset P)
    (sgn : P → ℤ) (valuation : P → ℕ)
    (hs : ∀ p ∈ support, sgn p = 1 ∨ sgn p = -1)
    (hneg : (∏ p ∈ support, sgn p ^ valuation p) = -1) :
    ∃ p ∈ support, sgn p = -1 ∧ Odd (valuation p) := by
  by_contra! h
  have hprod : (∏ p ∈ support, sgn p ^ valuation p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rcases hs p hp with h₁ | h₁
    · rw [h₁, one_pow]
    · rw [h₁, (h p hp h₁).neg_one_pow]
  exact (by decide : (1 : ℤ) ≠ -1) (hprod.symm.trans hneg)

/-- No uncut even-valuation packet can cancel a marked odd anchor. -/
public theorem odd_total_of_filtered_anchor {I : Type*} [DecidableEq I]
    (packets : Finset I) (anchor : I) (ha : anchor ∈ packets)
    (v : I → ℕ) (hodd : Odd (v anchor))
    (hrest : ∀ i ∈ packets.erase anchor, Even (v i)) :
    Odd (∑ i ∈ packets, v i) := by
  rw [← Finset.sum_erase_add _ _ ha]
  exact (even_iff_two_dvd.mpr (Finset.dvd_sum fun i hi =>
    even_iff_two_dvd.mp (hrest i hi))).add_odd hodd

/-- Marked odd anchors with disjoint positive support yield distinct witnesses,
even if the product of the anchor signs is positive. -/
public theorem distinct_witnesses {I P : Type*} (support : Finset P)
    (sgn : P → ℤ) (v : I → P → ℕ)
    (hs : ∀ p ∈ support, sgn p = 1 ∨ sgn p = -1)
    (hneg : ∀ i, (∏ p ∈ support, sgn p ^ v i p) = -1)
    (hcut : ∀ i j, i ≠ j → ∀ p, sgn p = -1 → v i p ≠ 0 → v j p = 0) :
    ∃ witness : I → P, Function.Injective witness ∧
      ∀ i, witness i ∈ support ∧ sgn (witness i) = -1 ∧ Odd (v i (witness i)) := by
  classical
  choose witness hw using fun i => odd_witness_of_negative_product support sgn (v i) hs (hneg i)
  refine ⟨witness, ?_, hw⟩
  intro i j heq
  by_contra hij
  have hi : v i (witness i) ≠ 0 := by
    intro hz
    simpa [hz] using (hw i).2.2
  have hj := hcut i j hij (witness i) (hw i).2.1 hi
  have hk : Odd (v j (witness i)) := by rw [heq]; exact (hw j).2.2
  simp [hj] at hk

end Yamamura.ResidueDegreeParitySieve
