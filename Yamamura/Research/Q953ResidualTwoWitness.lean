import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace Yamamura.Research.Q953ResidualTwoWitness

open scoped BigOperators

/-- Two independent weighted parity aggregates on residual primes force
two independent residual valuation vectors. No hypothesis on the
number or overlap of nonzero weights is necessary. -/
theorem two_residual_rows {ι : Type*} (s : Finset ι)
    (a b u v : ι → ZMod 2)
    (h : (∑ i ∈ s, u i*a i)*(∑ i ∈ s, v i*b i) -
         (∑ i ∈ s, u i*b i)*(∑ i ∈ s, v i*a i) ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ a i*b j-b i*a j ≠ 0 := by
  classical
  by_contra! hn
  apply h
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  have hz : a i*b j-b i*a j=0 := by
    by_cases he : i=j
    · subst j
      ring
    · exact hn i hi j hj he
  calc
    u i * a i * (v j * b j) - u i * b i * (v j * a j) =
      (u i * v j) * (a i * b j - b i * a j) := by ring
    _ = 0 := by rw [hz,mul_zero]

/-- Remove an identified (lower,upper) valuation row (0,1) from the
Lucas and Mersenne aggregates. Their residual determinant is one. -/
theorem residual_scalar_determinant :
    ((1:ZMod 2)-1*0)*(1-0*1) - (0-1*1)*(0-0*0)=1 := by decide

def lucasPair : ℕ → ℕ × ℕ
  | 0 => (2,1)
  | k+1 => let (a,b):=lucasPair k; (b,a+b)

private def anchorOK : Bool :=
  let p := 9082091
  let q := 953
  let r := 6048412
  let L := (lucasPair q).1
  let M := 2^q-1
  let y := Nat.powMod r p (p*p)
  (p==10*q*q+1) && (Nat.powMod r (q*q) p==1) && (Nat.powMod r q p != 1) &&
  (y==59850894917502) && (Nat.powMod y (q*q) (p*p)==1) &&
  (L%4==3) && (M%4==3) &&
  (Nat.powMod (L%p) ((p-1)/2) p==1) &&
  (Nat.powMod (M%p) ((p-1)/2) p==p-1)

-- Quadratic reciprocity: p = 3 (mod 4), L = 3 (mod 4), M = 3 (mod 4).
-- The Euler symbols (+1,-1) therefore correspond to (p/L)=-1, (p/M)=+1.
set_option maxRecDepth 16384 in
set_option exponentiation.threshold 1024 in
set_option maxHeartbeats 500000 in
theorem exact_anchor_chars : anchorOK = true := by decide

end Yamamura.Research.Q953ResidualTwoWitness
