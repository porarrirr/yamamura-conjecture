module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.Q7307ResidualRank

open scoped BigOperators

/-- Identity dual rows give two distinct independent residual prime rows
(as in #745), including a row with unequal packet parities. -/
theorem identity_dual {ι : Type*} (s : Finset ι)
    (a b u v : ι → ZMod 2)
    (ua : (∑ i ∈ s, u i*a i) = 1)
    (ub : (∑ i ∈ s, u i*b i) = 0)
    (va : (∑ i ∈ s, v i*a i) = 0)
    (vb : (∑ i ∈ s, v i*b i) = 1) :
    (∃ i ∈ s, a i ≠ b i) ∧
      (∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ a i*b j-b i*a j ≠ 0) := by
  classical
  constructor
  · by_contra! h
    have hh := Finset.sum_congr rfl (fun i hi => congrArg (u i * ·) (h i hi))
    rw [ua, ub] at hh
    exact one_ne_zero hh
  · by_contra! h
    have K :
        (∑ i ∈ s, u i*a i)*(∑ i ∈ s, v i*b i) -
         (∑ i ∈ s, u i*b i)*(∑ i ∈ s, v i*a i) = 0 := by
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
        · exact h i hi j hj he
      calc
        u i * a i * (v j * b j) - u i * b i * (v j * a j) =
            (u i * v j) * (a i * b j - b i * a j) := by ring
        _ = 0 := by rw [hz, mul_zero]
    rw [ua, ub, va, vb] at K
    simp at K

def exactProbe (p u v a b c : ℕ) : Bool :=
  let q := 7307
  let n := q*q
  let z := p-2
  let e (x : ℕ) := Nat.powMod (x % p) ((p-1)/2) p
  (p%4==3) && (2*p<=n) && (n<3*p) && (n<p*p) &&
  (Nat.powMod z q p==u) && (Nat.powMod u q p==v) &&
  (e (z-1)==a) && (e (u-1)==b) && (e (v-1)==c) &&
  (e 102299==1) && (e 20395839119==1)

set_option exponentiation.threshold 1024 in
theorem both_exact_probes :
    exactProbe 22247143 12972937 5313375 1 22247142 22247142 = true ∧
    exactProbe 22248091 5910300 12210305 1 1 22248090 = true := by decide +kernel

theorem both_probes_prime : Nat.Prime 22247143 ∧ Nat.Prime 22248091 := by norm_num

end Yamamura.Research.Q7307ResidualRank
