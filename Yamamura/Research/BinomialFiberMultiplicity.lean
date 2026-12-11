module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.BinomialFiberMultiplicity

open Polynomial Finset

variable {F : Type*} [Field F]

/-- All linear factors except the one used to select a fibre coordinate. -/
noncomputable def omitted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → F) (a : ι) : F[X] :=
  ∏ i ∈ univ.erase a, (X-C (z i))

theorem diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → F)
    (hz : Function.Injective z) (a : ι) : (omitted z a).eval (z a) ≠ 0 := by
  simp only [omitted, eval_prod, eval_sub, eval_X, eval_C]
  exact prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr fun h ↦ (mem_erase.mp hj).1 (hz h.symm)

theorem off_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → F)
    {a b : ι} (hab : b ≠ a) : (omitted z a).eval (z b) = 0 := by
  simp only [omitted, eval_prod, eval_sub, eval_X, eval_C]
  exact prod_eq_zero (mem_erase.mpr ⟨hab, mem_univ _⟩) (sub_self _)

theorem omitted_degree {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → F)
    (a : ι) : (omitted z a).natDegree = Fintype.card ι-1 := by
  unfold omitted
  rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (z i))]
  simp [card_erase_of_mem (mem_univ a)]

/-- The omitted-factor operators span the entire degree < t test space. -/
theorem interpolate {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → F)
    (hz : Function.Injective z) (P : F[X]) (hp : P.natDegree < Fintype.card ι) :
    (∑ a, C (P.eval (z a) / (omitted z a).eval (z a)) * omitted z a) = P := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ hz
  · intro b
    rw [eval_finsetSum, sum_eq_single_of_mem b (mem_univ b)]
    · simp [diagonal z hz b]
    · intro a _ ha
      simp [off_diagonal z (Ne.symm ha)]
  · rw [max_lt_iff]
    refine ⟨?_, hp⟩
    apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_)
      (Nat.sub_lt (by omega : 0 < Fintype.card ι) (by decide : 0 < (1:ℕ)))
    intro i _
    exact (natDegree_C_mul_le _ _).trans (omitted_degree z i).le

/-- Any linear test that kills the omitted-factor basis kills each low-degree test. -/
theorem row_completion {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → F)
    (hz : Function.Injective z) (L : F[X] →ₗ[F] F)
    (hrows : ∀ i, L (omitted z i)=0) (P : F[X]) (hp : P.natDegree < Fintype.card ι) :
    L P=0 := by
  rw [← interpolate z hz P hp, map_sum]
  simp only [← smul_eq_C_mul, map_smul, hrows, smul_zero, sum_const_zero]

/-- On positive exponents the full product cancels its inverted coefficient. -/
theorem omitted_fraction {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → F)
    (a : ι) (u : F) (h : ∀ i, u-z i ≠ 0) :
    (omitted z a).eval u / ∏ i, (u-z i) = (u-z a)⁻¹ := by
  simp only [omitted, eval_prod, eval_sub, eval_X, eval_C]
  rw [← mul_prod_erase univ _ (mem_univ a)]
  rw [mul_comm (u-z a), div_mul_eq_div_div, div_self ?_, div_eq_mul_inv, one_mul]
  exact prod_ne_zero_iff.mpr fun i _ ↦ h i

/-- All derivatives through order t vanish, while the next does not. -/
theorem exact_multiplicity (P : F[X]) (y : F) (t : ℕ) (hP : P ≠ 0)
    (hunit : (t.factorial:F) ∈ nonZeroDivisors F)
    (hrows : ∀ a ≤ t, (derivative^[a] P).IsRoot y)
    (hnext : ¬ (derivative^[t+1] P).IsRoot y) :
    P.rootMultiplicity y = t+1 := by
  have hlow :=
    lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hP hrows hunit
  have hhigh : ¬ t+1 < P.rootMultiplicity y :=
    fun h ↦ hnext (isRoot_iterate_derivative_of_lt_rootMultiplicity h)
  omega

/-- Degree budget for all the compressed roots, including their multiplicities. -/
theorem packing (P : F[X]) (S : Finset F) (m : ℕ) (hm : 0 < m)
    (h : ∀ y ∈ S, m ≤ P.rootMultiplicity y) : m*S.card ≤ P.natDegree := by
  classical
  have hs : S ⊆ P.roots.toFinset := by
    intro y hy
    apply Multiset.mem_toFinset.mpr
    have hp : 0 < P.roots.count y := by
      rw [count_roots]
      exact hm.trans_le (h y hy)
    simpa using Multiset.count_pos.mp hp
  calc
    m*S.card = ∑ _ ∈ S, m := by simp [mul_comm]
    _ ≤ ∑ y ∈ S, P.roots.count y := sum_le_sum fun i hi ↦ by simpa [count_roots] using h i hi
    _ ≤ ∑ y ∈ P.roots.toFinset, P.roots.count y := sum_le_sum_of_subset hs
    _ = P.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ P.natDegree := card_roots' P

open Mathlib.Tactic.Primality

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem mixed_anchor :
    let n : ℕ := 57^2
    n=3249 ∧ 6*2^11≤4*n ∧ 4*n<7*2^11 ∧ n<3251 ∧
    19*171=n ∧ 18≤171-19 ∧ 171 < (19+1)*18 ∧
    powMod 3251 18 171=1 ∧ powMod 3251 9 171≠1 ∧ powMod 3251 6 171≠1 ∧
    powMod 3251 342 n=1 ∧ powMod 3251 18 n≠1 := by
  decide +kernel

theorem control_primes : (31:ℕ).Prime ∧ (3251:ℕ).Prime := by norm_num

theorem angular_residue : powMod 1648 1625 3251 = 3250 := by decide +kernel

def positiveCoeffs : List ℕ :=
  [960,481,881,929,532,630,779,829,957]

def fallingNat (j k : ℕ) : ℕ :=
  (List.range k).foldl (fun c a ↦ c*(j-a)) 1

def positiveJet (k : ℕ) : ℕ :=
  ((List.range 9).foldl (fun a j ↦ if k≤j then
    (a + positiveCoeffs[j]! * fallingNat j k * powMod 960 (j-k) 961)%961
    else a) 0)

def positiveFold (i : ℕ) : ℕ :=
  ((List.range 16).foldl (fun a j ↦ if (j+1)%2=i then
    (a+powMod (j+1) 929 961*powMod 960 ((j+1)/2) 961)%961 else a)
    (if i=0 then 1 else 0))

theorem exact_positive_jet_control :
    ((List.range 9).all fun j ↦
      if j=0 then positiveCoeffs[j]! * 960 % 961 == 1
      else positiveCoeffs[j]! * (2*j) * (2*j-1) % 961 == 1) = true ∧
    positiveJet 0=279 ∧ positiveJet 1=806 ∧ positiveJet 2=403 ∧ positiveJet 3=123 ∧
    positiveFold 0=31 ∧ positiveFold 1=651 := by
  decide +kernel

end Yamamura.Research.BinomialFiberMultiplicity
