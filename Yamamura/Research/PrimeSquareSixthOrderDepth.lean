import Mathlib

namespace Yamamura.Research.PrimeSquareSixthOrderDepth

/-- Finite signed-product extraction, the algebraic core of the above-degree
valuation-difference test. Instantiate G with units of ZMod (q^k).
The arithmetic LTE and norm hypotheses are separate obligations. -/
theorem signed_even_factor_witness {ι G : Type*} [CommGroup G]
    (s : Finset ι) (a : ι → G) (e : ι → ℤ)
    (he : ∀ i ∈ s, ∃ k : ℤ, e i = 2 * k)
    (h : (∏ i ∈ s, a i ^ e i) ≠ 1) :
    ∃ i ∈ s, ∃ k : ℤ, k ≠ 0 ∧ e i = 2 * k ∧ a i ^ e i ≠ 1 := by
  classical
  have hw : ∃ i ∈ s, a i ^ e i ≠ 1 := by
    by_contra hn
    apply h
    apply Finset.prod_eq_one
    intro i hi
    by_contra hne
    exact hn ⟨i, hi, hne⟩
  obtain ⟨i, hi, hne⟩ := hw
  obtain ⟨k, hk⟩ := he i hi
  have hk0 : k ≠ 0 := by
    intro hz
    apply hne
    simp [hk, hz]
  exact ⟨i, hi, k, hk0, hk, hne⟩

end Yamamura.Research.PrimeSquareSixthOrderDepth
