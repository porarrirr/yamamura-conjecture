module

public import Mathlib

@[expose] public section

/-! Kernel-checked unique-dominant-term valuation input. Coefficient valuations and trace resultants remain unformalized. -/

namespace Yamamura.Research.UniqueValuationSum

/-- In a nonarchimedean valuation, a finite sum with a unique strictly dominant valuation is nonzero whenever that dominant valuation is nonzero. -/
public theorem sum_ne_zero_of_unique_dominant_valuation {R Γ₀ ι : Type*}
    [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] [DecidableEq ι]
    (v : Valuation R Γ₀) (s : Finset ι) (f : ι → R) {j : ι}
    (hj : j ∈ s) (hlt : ∀ i ∈ s \ {j}, v (f i) < v (f j))
    (hne : v (f j) ≠ 0) :
    (∑ i ∈ s, f i) ≠ 0 := by
  intro hsum
  have hval : v (∑ i ∈ s, f i) = v (f j) :=
    Valuation.map_sum_eq_of_lt v hj hlt
  rw [hsum, Valuation.map_zero] at hval
  exact hne hval.symm

end Yamamura.Research.UniqueValuationSum
