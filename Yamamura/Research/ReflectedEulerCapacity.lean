module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Yamamura.Research.ReflectedEulerCapacity

open Polynomial

/-- The Euler operator used by the integrated harmonic rows. -/
noncomputable def euler {K : Type*} [Field K] (P : K[X]) : K[X] :=
  derivative P * X

/-- At a nonzero point, vanishing Euler jets imply vanishing derivative jets. -/
theorem eval_iterate_derivative_of_euler_jets
    {K : Type*} [Field K] {y : K} (hy : y ≠ 0)
    (r : ℕ) (P : K[X])
    (h : ∀ j ≤ r, ((euler^[j]) P).eval y = 0) :
    ((derivative^[r]) P).eval y = 0 := by
  induction r generalizing P with
  | zero => simpa using h 0 le_rfl
  | succ r ih =>
    have hP := ih P (fun j hj => h j (by omega))
    have h' : ∀ j ≤ r, ((euler^[j]) (euler P)).eval y = 0 := by
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact h (j+1) (by omega)
    have hD := ih (euler P) h'
    simp only [euler, iterate_derivative_derivative_mul_X, eval_add, eval_mul, eval_X,
      nsmul_eq_mul, eval_natCast, hP, mul_zero, add_zero] at hD
    exact (mul_eq_zero.mp hD).resolve_right hy

/-- The jet-to-root-multiplicity step, with the characteristic cutoff explicit. -/
theorem rootMultiplicity_gt_of_euler_jets
    {K : Type*} [Field K] {P : K[X]} {y : K} {r : ℕ}
    (hP : P ≠ 0) (hy : y ≠ 0)
    (hchar : ∀ j : ℕ, j ≤ r → j ≠ 0 → (j : K) ≠ 0)
    (h : ∀ j ≤ r, ((euler^[j]) P).eval y = 0) :
    r < P.rootMultiplicity y := by
  apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hP
  · intro j hj
    exact eval_iterate_derivative_of_euler_jets hy j P (fun i hi => h i (hi.trans hj))
  · intro j hj hn
    simpa using hchar j hj hn

/-- The auxiliary polynomial's degree simultaneously counts all roots with
    their multiplicities, not one Frobenius orbit at a time. -/
theorem pooled_degree_budget
    {K : Type*} [Field K] (P : K[X]) (ys : Finset K) (c : ℕ)
    (h : ∀ y ∈ ys, c ≤ P.rootMultiplicity y) :
    c * ys.card ≤ P.natDegree := by
  classical
  have hh : c • ys.val ≤ P.roots := by
    apply Multiset.le_iff_count.mpr
    intro y
    rw [Multiset.count_nsmul, Polynomial.count_roots]
    by_cases hy : y ∈ ys
    · rw [Multiset.count_eq_one_of_mem ys.nodup hy, mul_one]
      exact h y hy
    · rw [Multiset.count_eq_zero_of_notMem hy, mul_zero]
      omega
  calc
    c * ys.card = (c • ys.val).card := (Multiset.card_nsmul _ _).symm
    _ ≤ P.roots.card := Multiset.card_le_card hh
    _ ≤ P.natDegree := Polynomial.card_roots' P

/-- The two interval groups have the same translation under reflection. -/
theorem reflected_short_shift (p M v s : ℤ) :
    p - M*(v-1) - ((s+1)+M) = p - (M*v+s) - 1 := by ring

theorem reflected_long_shift (p M v s : ℤ) :
    p - M*v - (1+s) = p - (M*v+s) - 1 := by ring

/-- Add the two degree budgets at a short band. -/
theorem residual_budget (M s v R : ℕ) (hs : s ≤ M)
    (h₁ : s*R ≤ v) (h₂ : (M-s)*R < v) :
    M*R < 2*v := by
  calc
    M*R = s*R + (M-s)*R := by rw [← Nat.add_mul, Nat.add_sub_of_le hs]
    _ < 2*v := by omega

/-- When both intervals have disjoint reflected translates, their total
    budget is twice as strong, rounded to the integral quotient. -/
theorem doubled_reflected_budget (M s v R : ℕ) (hs : s ≤ M)
    (h₁ : 2*s*R ≤ v) (h₂ : 2*(M-s)*R < v) :
    M*R+1 ≤ v := by
  have h := residual_budget M s v (2*R) hs (by simpa [Nat.mul_assoc,Nat.mul_left_comm] using h₁)
    (by simpa [Nat.mul_assoc,Nat.mul_left_comm] using h₂)
  have heq : M*(2*R) = 2*(M*R) := by ring
  rw [heq] at h
  omega

/-- Even if a reflected row agrees with the constant row, a nonzero
    constant is detectable, rather than being lost to this identification. -/
theorem constant_row_contradiction {K : Type*} [Field K] (a c : K)
    (h : a = 0) (h' : c+a = 0) : c = 0 := by simpa [h] using h'

def fitsLeading (b p M R : ℕ) (reciprocal : Bool) : Bool :=
  let v := b/M
  let s := b%M
  let δ := if reciprocal then p-b-1 else 0
  decide (0 < v ∧ (s+min s δ)*R ≤ v ∧ (M-s+min (M-s) δ)*R < v)

/-- Exact inequalities used in the examples; field orders are separately replayed. -/
theorem mixed_ordinary_exclusion : fitsLeading 15 29 3 2 false = false := by decide +kernel

theorem mixed_reciprocal_exclusion :
    fitsLeading 57 229 5 2 false = true ∧
    fitsLeading 57 229 5 2 true = false := by decide +kernel

theorem pooled_pair_exclusion :
    fitsLeading 28 113 3 2 true = true ∧
    fitsLeading 28 113 3 4 true = false := by decide +kernel

theorem above_reciprocal_strict_cut : (7+1)*6 ≤ 441/7 ∧
    441/7 < 2*7*6 := by decide +kernel

end Yamamura.Research.ReflectedEulerCapacity
