module

public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Yamamura.Research.PenultimatePrimeSquarePanel

/-- Balancing one sign in each shared residue cell makes its joint count
one constant multiple of the corresponding second-prime count. -/
theorem shared_cell_balance {ι : Type*} (S : Finset ι) (f g : ι → ℕ)
    (m : ℕ) (h : ∀ i ∈ S, f i = m) :
    (∑ i ∈ S, f i * g i) = m * (∑ i ∈ S, g i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem crt_coverage_arithmetic :
    (7464960-1877760)*648 = (7464960:ℕ)*485 := by decide

theorem seed_and_window :
    113^2/7^4 = 5 ∧ 113^2/11^3 = 9 ∧
    (7^4*5)*100 < 12600*99 ∧ 12900*101 < (7^4*6)*100 ∧
    (3*2^12)*100 < 12600*99 ∧ 12900*101 < (7*2^11)*100 ∧
    9*11^3 < 12600 ∧ 12900 < 10*11^3 := by decide

theorem adjacent_strict_q3 :
    (30516993:ℕ)^2 / 313^5 = 310 ∧
    3*2^49 ≤ 2*(30516993:ℕ)^2 ∧ 4*(30516993:ℕ)^2 < 7*2^49 := by
  decide

end Yamamura.Research.PenultimatePrimeSquarePanel
