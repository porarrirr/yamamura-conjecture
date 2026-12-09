import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Ring

namespace Yamamura.Research.SquareMultinormTransfer

open scoped BigOperators

/-- A normalized Bézout combination of the residue degrees routes any
zero-sum valuation vector along pairwise norm intersections. -/
theorem transfer_rows {ι : Type*} (s : Finset ι)
    (f c v : ι → ℤ) (hbezout : ∑ j ∈ s, c j * f j = 1)
    (hzero : ∑ j ∈ s, v j = 0) (i : ι) :
    ∑ j ∈ s, (c j * f j * v i - c i * f i * v j) = v i := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hbezout, hzero, one_mul, mul_zero, sub_zero]

theorem transfer_antisymm {ι : Type*} (f c v : ι → ℤ) (i j : ι) :
    c j * f j * v i - c i * f i * v j =
      -(c i * f i * v j - c j * f j * v i) := by
  exact (neg_sub _ _).symm

theorem transfer_dvd {ι : Type*} (f c v : ι → ℤ) (i j : ι)
    (hi : f i ∣ v i) (hj : f j ∣ v j) :
    f i * f j ∣ c j * f j * v i - c i * f i * v j := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  exact ⟨c j * a - c i * b, by rw [ha, hb]; ring⟩

/-- An odd field-embedding index changes a norm by a square multiplier. -/
theorem odd_index_square_multiplier {M : Type*} [CommMonoid M] (x : M)
    (a : ℕ) : x ^ (2 * a + 1) = x * (x ^ a * x ^ a) := by
  rw [pow_succ, two_mul, pow_add, mul_comm]

end Yamamura.Research.SquareMultinormTransfer
