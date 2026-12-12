module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Yamamura.Research.ReflectedEulerCapacity

open Polynomial

/-- The Euler operator used by the integrated harmonic rows. -/
noncomputable def euler {K : Type*} [Field K] (P : K[X]) : K[X] :=
  derivative P * X

/-- Euler differentiation is diagonal in the monomial basis. -/
theorem coeff_euler {K : Type*} [Field K] (P : K[X]) (j : ℕ) :
    (euler P).coeff j = (j : K) * P.coeff j := by
  cases j with
  | zero => simp [euler]
  | succ j =>
    rw [euler, coeff_mul_X, coeff_derivative]; simp [mul_comm]

noncomputable def shiftedEuler {K : Type*} [Field K] (M a : K) (P : K[X]) :
    K[X] := C M * euler P + C a * P

noncomputable def applyOffsets {K : Type*} [Field K] (M : K)
    (offsets : List K) (P : K[X]) : K[X] :=
  offsets.foldr (shiftedEuler M) P

/-- The coefficient action underlying each deleted-pole row identity. -/
theorem coeff_applyOffsets {K : Type*} [Field K] (M : K)
    (offsets : List K) (P : K[X]) (j : ℕ) :
    (applyOffsets M offsets P).coeff j =
      (offsets.map (fun a => M*(j : K)+a)).prod * P.coeff j := by
  induction offsets with
  | nil => simp [applyOffsets]
  | cons a as ih =>
    simp only [applyOffsets, List.foldr_cons, shiftedEuler, coeff_add, coeff_C_mul,
      coeff_euler, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    ring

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

theorem reciprocal_symmetrization_strict_cut :
    (2*17-1)*24 ≤ 14161/17-1 ∧
    2*17*24 ≤ 14161/17 ∧
    14161/17+1 < (2*17+1)*24 := by decide +kernel

/-- The leading-jet cancellation at an arbitrary pair of reciprocal
    rotation intersections leaves this nonzero next coefficient. -/
theorem reflected_slope_difference {K : Type*} [Field K]
    (n k x a : K) (h : k+2 ≠ 0) :
    ((n-1)*x-2*a)/(k+2) -
      ((n-1)*x-((n-1-2*k)*x+2*a)/(k+2)) = -k*(n+1)*x/(k+2) := by
  field_simp
  ring

/-- The leading Euler scalar in the final symmetrization cannot be the
    residue characteristic in the separated, odd-degree regime. -/
theorem n_add_M_lt_p (n M p : ℕ) (hn : n%2=1) (hM : M%2=1) (hp : p%2=1)
    (hgap : n+M ≤ p) : n+M < p := by omega

/-- A residue-step intersection of size at least three survives two
    forbidden exact values. -/
theorem exists_unblocked_step {α : Type*} (S : Finset α)
    (h : 2 < S.card) (a b : α) : ∃ t ∈ S, t ≠ a ∧ t ≠ b := by
  classical
  by_contra hn
  have hs : S ⊆ ({a,b} : Finset α) := by
    intro t ht
    by_cases ha : t = a
    · simp [ha]
    by_cases hb : t = b
    · simp [hb]
    exact (hn ⟨t,ht,ha,hb⟩).elim
  exact (not_le_of_gt h) ((Finset.card_le_card hs).trans Finset.card_le_two)

/-- Two allowed steps with quotient g generate g. This is the abstract
    Cayley connectivity step in the maximal-ratio graph. -/
theorem subgroup_le_generated_of_step_pairs {G : Type*} [Group G]
    (T : Set G) (H : Subgroup G)
    (h : ∀ g ∈ H, ∃ u ∈ T, g*u ∈ T) :
    H ≤ Subgroup.closure T := by
  intro g hg
  obtain ⟨u,hu,hgu⟩ := h g hg
  have hz := (Subgroup.closure T).mul_mem (Subgroup.subset_closure hgu)
    ((Subgroup.closure T).inv_mem (Subgroup.subset_closure hu))
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using hz

/-- Order and unit arithmetic of the synthetic constant-shift anchor. -/
theorem maximal_ratio_shift_anchor :
    Nat.powMod 865 49 883 = 1 ∧ Nat.powMod 865 7 883 ≠ 1 ∧
    Nat.powMod 782 49 883 = 1 ∧ Nat.powMod 782 7 883 ≠ 1 ∧
    (865*782)%883 ≠ 1 ∧
    Nat.powMod ((865*Nat.powMod 782 881 883)%883) 49 883 = 1 ∧
    Nat.powMod ((865*Nat.powMod 782 881 883)%883) 7 883 ≠ 1 ∧
    Nat.powMod 163 441 883 = 1 := by decide +kernel

end Yamamura.Research.ReflectedEulerCapacity
