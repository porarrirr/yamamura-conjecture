module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.AboveDegreeRelative

open Polynomial Finset

variable {F : Type*} [Field F]

noncomputable def poleProduct (q j : ℕ) (t : F) : F[X] :=
  ∏ k ∈ (range q).erase j, (X + C (t * k))

noncomputable def numerator (q : ℕ) (t y : F) : F[X] :=
  ∑ j ∈ range q, C (y^j) * poleProduct q j t

theorem geom_zero (q : ℕ) (y : F) (hy : y ≠ 1) (hpow : y^q=1) :
    ∑ j ∈ range q, y^j = 0 := by
  have h := geom_sum_mul y q
  rw [hpow, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hy)

theorem product_data (q j : ℕ) (t : F) (hj : j ∈ range q) :
    (poleProduct q j t).Monic ∧ (poleProduct q j t).natDegree=q-1 := by
  constructor
  · exact monic_prod_of_monic _ _ fun i _ ↦ monic_X_add_C _
  · unfold poleProduct
    rw [natDegree_prod]
    · simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one,
        card_erase_of_mem hj, card_range]
    · exact fun i _ ↦ (monic_X_add_C (t * i)).ne_zero

/-- The torsion condition cancels the top coefficient exactly. -/
theorem numerator_degree (q : ℕ) (hq : 2 ≤ q) (t y : F) (hy : y ≠ 1)
    (hpow : y^q=1) : (numerator q t y).natDegree ≤ q-2 := by
  have hle : (numerator q t y).natDegree ≤ q-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (product_data q j t hj).2.le
  have hc : (numerator q t y).coeff (q-1) = 0 := by
    unfold numerator
    rw [finsetSum_coeff]
    refine (sum_congr rfl ?_).trans (geom_zero q y hy hpow)
    intro j hj
    rw [coeff_C_mul, ← (product_data q j t hj).2, coeff_natDegree,
      (product_data q j t hj).1, mul_one]
  by_contra h
  have he : (numerator q t y).natDegree = q-1 := by omega
  have hne : numerator q t y ≠ 0 := by
    intro hzero
    simp only [hzero, natDegree_zero] at he
    omega
  rw [← he, coeff_natDegree] at hc
  exact hne (leadingCoeff_eq_zero.mp hc)

theorem numerator_nonzero (q : ℕ) (hq : 0 < q) (t y : F)
    (hunits : ∀ k ∈ (range q).erase 0, t*(k:F) ≠ 0) :
    numerator q t y ≠ 0 := by
  intro h
  have hz := congrArg (eval 0) h
  unfold numerator at hz
  rw [eval_finsetSum, sum_eq_single 0] at hz
  · simp only [pow_zero, eval_mul, eval_C, one_mul, eval_zero] at hz
    simp only [poleProduct, eval_prod, eval_add, eval_X, eval_C, zero_add] at hz
    exact (prod_ne_zero_iff.mpr hunits) hz
  · intro b hb hb0
    simp only [eval_mul, eval_C, poleProduct, eval_prod, eval_add, eval_X, zero_add]
    rw [prod_eq_zero (i := 0) (mem_erase.mpr ⟨Ne.symm hb0, mem_range.mpr hq⟩)]
    · rw [mul_zero]
    · simp
  · simp [hq]

theorem numerator_eval (q : ℕ) (t y z : F)
    (h : ∀ i ∈ range q, z+t*(i:F) ≠ 0) :
    (numerator q t y).eval z =
      (∏ i ∈ range q, (z+t*(i:F))) * ∑ j ∈ range q, y^j/(z+t*(j:F)) := by
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, poleProduct,
    eval_prod, eval_add, eval_X, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← mul_prod_erase (range q) (fun i ↦ z+t*(i:F)) hj]
  rw [div_eq_mul_inv]
  let A := z+t*(j:F)
  let B := ∏ i ∈ (range q).erase j, (z+t*(i:F))
  change y^j*B = (A*B)*(y^j*A⁻¹)
  symm
  calc
    (A*B)*(y^j*A⁻¹) = (A*A⁻¹)*(y^j*B) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ (h j hj), one_mul]

/-- Row vanishing on t−1 distinct points contradicts a maximal relative length. -/
theorem strong_row_cut (q t : ℕ) (hq : 2 ≤ q) (ht : q ≤ t)
    (u y : F) (hy : y ≠ 1) (hpow : y^q=1)
    (hunits : ∀ k ∈ (range q).erase 0, u*(k:F) ≠ 0)
    (f : Fin (t-1) → F) (hf : Function.Injective f)
    (heval : ∀ j, (numerator q u y).eval (f j)=0) : False := by
  apply numerator_nonzero q (by omega) u y hunits
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf heval
  rw [Fintype.card_fin]
  have h := numerator_degree q hq u y hy hpow
  omega

/-- A nonzero interpolation test polynomial restricts the absolute residue degree. -/
theorem residue_degree_bound {K E : Type*} [Field K] [Field E] [Algebra K E]
    (y : E) (G : K[X]) (hG : G ≠ 0) (h : aeval y G = 0) (m : ℕ)
    (hdeg : G.natDegree ≤ m) : (minpoly K y).natDegree ≤ m :=
  (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y hG h)).trans hdeg

/-- Converting the bound downstairs to one on the absolute degree upstairs. -/
theorem joint_degree_cut (q t f : ℕ) (h : f ≤ q-t) (ht : t ≤ q) :
    t*f + t*t ≤ t*q := by
  have ha := Nat.mul_le_mul_left t h
  rw [Nat.mul_sub_left_distrib] at ha
  have hc := Nat.mul_le_mul_left t ht
  omega

open Mathlib.Tactic.Primality

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def probe : ℕ := 9281
def qroot : ℕ := 29
def deg : ℕ := qroot^2

theorem prime_data : probe.Prime ∧ qroot.Prime := by norm_num [probe, qroot]

theorem anchor_geometry :
    6*2^9≤4*deg ∧ 4*deg<7*2^9 ∧ deg<probe ∧
    probe%qroot=1 ∧ probe%deg≠1 ∧ powMod probe qroot deg=1 := by
  decide +kernel

/-- Direct executable fold at the unique stationary prime-conductor residue. -/
def foldedValue (m x : ℕ) : ℕ :=
  let pp := probe^m
  let invExp := (probe-1)*probe^(m-1)-1
  let folded := (List.range deg).foldl
    (fun acc j ↦ (acc + powMod x (j+1) pp * powMod (j+1) invExp pp) % pp) 1
  folded

theorem anchor_lift :
    powMod 4267 29 probe=1 ∧ 4267≠1 ∧ powMod 4267 probe (probe^2)=24209115 ∧
    powMod 24209115 29 (probe^2)=1 ∧
    foldedValue 2 24209115=probe*3061 ∧ 3061<probe := by
  decide +kernel

theorem joint_anchor_geometry :
    let n := 20169^2
    6*2^28≤4*n ∧ 4*n<7*2^28 ∧ n<407505019 ∧
    19683*20667=n ∧ 19683^2<n ∧ 19683*6806+19683^2>n ∧
    powMod 407505019 6806 20667=1 ∧ powMod 407505019 3403 20667≠1 ∧
    powMod 407505019 166 20667≠1 ∧ powMod 407505019 82 20667≠1 ∧
    powMod 407505019 133962498 n=1 ∧ powMod 407505019 44654166 n≠1 := by
  decide +kernel

end Yamamura.Research.AboveDegreeRelative
