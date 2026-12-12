module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Degree.Monomial
public import Mathlib.Tactic.FieldSimp

/-!
# Stationary module angular transfer
The odd-block sign identity and Jacobi recombination used by the
stationary quotient. The arithmetic of cyclotomic ideals is not formalized here.
-/

@[expose] public section

namespace Yamamura.StationaryModuleAngular

open Equiv Equiv.Perm

/-- A block permutation and its transport on each fiber have independent signs. -/
theorem block_sign {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (q : Perm α) (f : α → Perm β) :
    sign ((prodCongrRight f).trans (prodCongr q (Equiv.refl β))) =
      sign q ^ Fintype.card β * ∏ a, sign (f a) := by
  have h : prodCongr q (Equiv.refl β) = prodCongrLeft (fun _ : β => q) := by
    ext x <;> rfl
  rw [sign_trans, h, sign_prodCongrLeft, sign_prodCongrRight]
  simp

private theorem units_int_pow_odd (z : ℤˣ) {n : ℕ} (hn : Odd n) : z ^ n = z := by
  rcases Int.units_eq_one_or z with hz | hz
  · simp [hz]
  · rw [hz]
    exact hn.neg_one_pow

/-- For an odd base and fiber, identical within-fiber signs occur once in the
total sign. Translation in an odd finite group has sign one, so choices of
coset representatives do not change the common sign. -/
theorem odd_block_sign {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] (q : Perm α) (f : α → Perm β) (c : ℤˣ)
    (ha : Odd (Fintype.card α)) (hb : Odd (Fintype.card β))
    (hc : ∀ a, sign (f a) = c) :
    sign ((prodCongrRight f).trans (prodCongr q (Equiv.refl β))) =
      sign q * c := by
  rw [block_sign, units_int_pow_odd _ hb]
  simp_rw [hc]
  rw [Finset.prod_const, Finset.card_univ, units_int_pow_odd _ ha]

/-- Recombine two unchanged tail determinants across any prime-power jump. -/
theorem jacobi_jump (a : ℤ) (p i j : ℕ) :
    jacobiSym a (p ^ i * p ^ j) = jacobiSym a p ^ i * jacobiSym a p ^ j := by
  rw [← pow_add, jacobiSym.pow_right, pow_add]

/-- Two local hits may have even rational cardinality and a nontrivial angular row. -/
example : jacobiSym 2 31 ^ 2 = 1 ∧ jacobiSym (2 + 1) 31 * jacobiSym (4 + 1) 31 = -1 := by
  norm_num


section Cauchy

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]
variable {m : ℕ}

private noncomputable def omitPole (t : Fin m → K) (i : Fin m) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (t j))

private lemma omitPole_monic (t : Fin m → K) (i : Fin m) : (omitPole t i).Monic := by
  exact monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private lemma omitPole_natDegree (t : Fin m → K) (i : Fin m) :
    (omitPole t i).natDegree = m - 1 := by
  classical
  unfold omitPole
  rw [natDegree_prod]
  · simp
  · intro j hj
    exact X_sub_C_ne_zero _

private noncomputable def poleNumerator (t w : Fin m → K) : K[X] :=
  ∑ i, C (w i) * omitPole t i

private lemma poleNumerator_natDegree (t w : Fin m → K) :
    (poleNumerator t w).natDegree ≤ m - 1 := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro i hi
  calc
    (C (w i) * omitPole t i).natDegree ≤ (C (w i)).natDegree + (omitPole t i).natDegree :=
      natDegree_mul_le
    _ = m - 1 := by simp [omitPole_natDegree]

private lemma poleNumerator_topCoeff (t w : Fin m → K) :
    (poleNumerator t w).coeff (m - 1) = ∑ i, w i := by
  classical
  unfold poleNumerator
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, ← omitPole_natDegree t i, coeff_natDegree, (omitPole_monic t i).leadingCoeff,
    mul_one]

private lemma omitPole_eval_self (t : Fin m → K) (i : Fin m)
    (ht : Function.Injective t) : (omitPole t i).eval (t i) ≠ 0 := by
  classical
  unfold omitPole
  rw [eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact fun h => (Finset.mem_erase.mp hj).1 (ht h).symm

private lemma omitPole_eval_other (t : Fin m → K) {i j : Fin m} (h : j ≠ i) :
    (omitPole t i).eval (t j) = 0 := by
  classical
  unfold omitPole
  rw [eval_prod]
  apply Finset.prod_eq_zero (i := j) (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
  simp

/-- The sole possible kernel vector for m−1 Cauchy rows cannot have zero
sum of pole weights. This is the above-degree full-fibre obstruction. -/
theorem cauchy_zero_sum_no_kernel {m : ℕ} (hm : 2 ≤ m) (t w : Fin m → K)
    (row : Fin (m - 1) → K) (ht : Function.Injective t) (hr : Function.Injective row)
    (havoid : ∀ i j, row i ≠ t j) (hs : ∑ i, w i = 0)
    (hrows : ∀ i, ∑ j, w j / (row i - t j) = 0) :
    ∀ i, w i = 0 := by
  classical
  let Q : K[X] := poleNumerator t w
  have hdeg : Q.natDegree < m - 1 := by
    have h₁ : Q.natDegree ≤ m - 1 := poleNumerator_natDegree t w
    have h₂ : Q.coeff (m - 1) = 0 := (poleNumerator_topCoeff t w).trans hs
    have h₃ := natDegree_le_pred h₁ h₂
    omega
  have hrQ (i : Fin (m - 1)) : Q.eval (row i) = 0 := by
    dsimp [Q, poleNumerator]
    rw [eval_finsetSum]
    let D := ∏ j, (row i - t j)
    calc
      (∑ j, (C (w j) * omitPole t j).eval (row i)) =
          ∑ j, D * (w j / (row i - t j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [eval_mul, eval_C, omitPole, eval_prod, eval_sub, eval_X]
        dsimp [D]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        field_simp [sub_ne_zero.mpr (havoid i j)]
      _ = 0 := by rw [← Finset.mul_sum, hrows i, mul_zero]
  have hzero : Q = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hr hrQ (by simpa using hdeg)
  intro i
  have hval : Q.eval (t i) = 0 := by rw [hzero, eval_zero]
  have h_eval : Q.eval (t i) = w i * (omitPole t i).eval (t i) := by
    dsimp [Q, poleNumerator]
    rw [eval_finsetSum, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [omitPole_eval_other t (Ne.symm hj)]
    · simp
  exact (mul_eq_zero.mp (h_eval.symm.trans hval)).resolve_right (omitPole_eval_self t i ht)

/-- The nonconstant rows of a square-degree harmonic remainder cannot
all vanish at a nonidentity lower root, when 1 through m² are units. -/
theorem square_harmonic_row_nonzero (m : ℕ) (hm : 2 ≤ m) (x : K)
    (hx : x^m = 1) (hx' : x ≠ 1)
    (hden : ∀ k : ℕ, 0 < k → k ≤ m*m → (k : K) ≠ 0) :
    ∃ i : Fin (m-1), (∑ j : Fin m, x^(j : ℕ) / (((i : ℕ)+1+m*(j : ℕ) : ℕ) : K)) ≠ 0 := by
  classical
  let pole : Fin m → K := fun j => -((m : K) * (j : ℕ))
  let row : Fin (m - 1) → K := fun i => ((i : ℕ) + 1 : ℕ)
  have hsmall (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) (h : (a : K) = (b : K)) : a = b := by
    wlog hle : a ≤ b generalizing a b
    · exact (this b a hb ha h.symm (by omega)).symm
    by_contra hne
    have hbound : b-a ≤ m*m := by
      have hsq : m ≤ m*m := by simpa using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
      omega
    exact hden (b-a) (by omega) hbound (by rw [Nat.cast_sub hle, h, sub_self])
  have hmK : (m : K) ≠ 0 := hden m (by omega)
    (by simpa using Nat.mul_le_mul_left m (show 1 ≤ m by omega))
  have hpole : Function.Injective pole := by
    intro a b h
    apply Fin.ext
    exact hsmall _ _ a.isLt.le b.isLt.le (mul_left_cancel₀ hmK (neg_injective h))
  have hrow : Function.Injective row := by
    intro a b h
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    have hz := hsmall ((a : ℕ)+1) ((b : ℕ)+1) (by omega) (by omega) h
    omega
  have hdiff (i : Fin (m-1)) (j : Fin m) :
      row i - pole j = (((i : ℕ)+1+m*(j : ℕ) : ℕ) : K) := by
    simp [row, pole, sub_neg_eq_add]
  have hav (i : Fin (m-1)) (j : Fin m) : row i ≠ pole j := by
    apply sub_ne_zero.mp
    rw [hdiff]
    apply hden _ (by omega)
    have H : m * ((j : ℕ)+1) ≤ m*m := Nat.mul_le_mul_left m (by omega)
    rw [Nat.mul_add, mul_one] at H
    have hi := i.isLt
    omega
  have hsum : (∑ j : Fin m, x^(j : ℕ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    have z := geom_sum_mul x m
    rw [hx, sub_self] at z
    exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hx')
  by_contra! hz
  have hrows (i : Fin (m-1)) :
      (∑ j : Fin m, x^(j : ℕ) / (row i - pole j)) = 0 := by
    simpa only [hdiff] using hz i
  have H := cauchy_zero_sum_no_kernel hm pole (fun j => x^(j : ℕ)) row hpole hrow hav hsum hrows
    ⟨0, by omega⟩
  simp at H

end Cauchy

/-- At a below-degree prime the actual reduced band has fewer than s roots. -/
theorem square_band_lt {s p P : ℕ} (hs : 0 < s) (hP : 0 < P) (hpP : p ≤ P)
    (hmax : s * s < P * p) : (s * s) / P < s := by
  by_cases h : p ≤ s
  · exact ((Nat.div_lt_iff_lt_mul hP).2 (by simpa [Nat.mul_comm] using hmax)).trans_le h
  · apply (Nat.div_lt_iff_lt_mul hP).2
    exact Nat.mul_lt_mul_of_pos_left ((Nat.lt_of_not_ge h).trans_le hpP) hs

/-- An incomplete actual fibre leaves a survivor in the lifted odd profile. -/
theorem fibre_parity_empty_iff {α β : Type*} (π : β → α)
    (lower : Set α) (upper : Set β)
    (gap : ∀ x ∈ lower, ∃ y, π y = x ∧ y ∉ upper) :
    π ⁻¹' lower = upper ↔ lower = ∅ ∧ upper = ∅ := by
  constructor
  · intro h
    have hl : lower = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨y, hy, hnot⟩ := gap x hx
      exact hnot (h ▸ (show y ∈ π ⁻¹' lower by simpa [hy] using hx))
    constructor
    · exact hl
    · simpa [hl] using h.symm
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Equal-size fibres give the merged norm as the upper norm times an
s-th power of the lower norm. -/
theorem norm_pullback {α β M : Type*} [DecidableEq α] [CommMonoid M]
    (L : Finset α) (U : Finset β) (π : β → α) (a : α → M) (b : β → M)
    (s : ℕ) (hmap : ∀ y ∈ U, π y ∈ L)
    (hcard : ∀ x ∈ L, (U.filter (fun y => π y = x)).card = s) :
    (∏ y ∈ U, b y * a (π y)) = (∏ y ∈ U, b y) * (∏ x ∈ L, a x)^s := by
  rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise_of_maps_to' hmap a]
  congr 1
  simp_rw [Finset.prod_const]
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun x hx => by rw [hcard x hx])

/-- The comparison of adjacent Smith orders annihilates the lower-left block
modulo their quotient. -/
theorem smith_block_dvd (m r q v u : ℕ) (hm : 0 < m)
    (h : m * q * r * v ∣ m * u) : r ∣ u := by
  have h' : m * (q * r * v) ∣ m * u := by simpa [mul_assoc] using h
  have h'' := Nat.dvd_of_mul_dvd_mul_left hm h'
  exact (show r ∣ q * r * v from ⟨q*v, by ac_rfl⟩).trans h''

example : 6 * 8388608 < 4 * 3579 ^ 2 ∧ 4 * 3579 ^ 2 < 7 * 8388608 := by
  omega

example : (17 : ZMod 19)^3579 = 7 ∧ (8 : ZMod 19)^3579 = 18 := by
  have h17 : (17 : ZMod 19)^18 = 1 := by decide
  have h8 : (8 : ZMod 19)^18 = 1 := by decide
  rw [show (3579 : ℕ) = 18 * 198 + 15 by decide]
  simp only [pow_add, pow_mul, h17, h8, one_pow, one_mul]
  decide

example : jacobiSym 4 19 = 1 ∧ jacobiSym 3 19 = -1 ∧ jacobiSym 6 7 = -1 := by
  norm_num

end Yamamura.StationaryModuleAngular
