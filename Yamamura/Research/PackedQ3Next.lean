module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Basic
public import Mathlib.Data.ZMod.Basic

public section

namespace Yamamura.Research.PackedQ3Next

/-- (Dyadic index, first odd root, last odd root, number of roots). -/
def blocks : List (Nat × Nat × Nat × Nat) :=
  [(74,168327653395,181814645669,6743496138),
   (75,238051250353,257124737743,9536743696)]

/-- Endpoint inequalities include the immediately adjacent odd roots. -/
theorem endpointArithmetic :
    (blocks.all fun (k,a,b,n) => decide (
      a % 2 = 1 ∧ b % 2 = 1 ∧
      2*(a-2)^2 < 3*2^k ∧ 3*2^k ≤ 2*a^2 ∧
      4*b^2 < 7*2^k ∧ 7*2^k ≤ 4*(b+2)^2 ∧ a+2*(n-1)=b)) = true := by
  decide

theorem exactFiniteCount :
    (blocks.map fun (_,_,_,n) => n).sum = 16280239834 := by
  decide

/-- A binary row span of dimension at most one cannot detect all three
nonzero functionals. The masks used by the external checker supply these
tests respectively for the lower packet, full product and their sum. -/
theorem threeTestsExcludeOneLine (x y : Bool) :
    ¬ (x = true ∧ y = true ∧ xor x y = true) := by
  cases x <;> cases y <;> decide

open scoped BigOperators

/-- A mask annihilating the small columns but detecting an actual character
sum forces a nonzero valuation parity at a prime outside the small set. -/
theorem maskForcesOutside {ι κ : Type*} [DecidableEq ι]
    (support small : Finset ι) (mask : Finset κ)
    (matrix : κ → ι → ZMod 2) (parity : ι → ZMod 2)
    (zeroOnSmall : ∀ l ∈ small, ∑ p ∈ mask, matrix p l = 0)
    (observed : ∑ p ∈ mask, ∑ l ∈ support, matrix p l * parity l = 1) :
    ∃ l ∈ support, l ∉ small ∧ parity l ≠ 0 := by
  classical
  by_contra! nowhere
  have hz : ∑ p ∈ mask, ∑ l ∈ support, matrix p l * parity l = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l hl
    rw [← Finset.sum_mul]
    by_cases h : l ∈ small
    · rw [zeroOnSmall l h, zero_mul]
    · rw [nowhere l hl h, mul_zero]
  exact zero_ne_one (hz.symm.trans observed)

end Yamamura.Research.PackedQ3Next
