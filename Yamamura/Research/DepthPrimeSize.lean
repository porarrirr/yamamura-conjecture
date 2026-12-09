module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Finite arithmetic underlying the prime-size versus depth reduction.
The cyclotomic support and prime-sum estimates are proved in the strategy note. -/

@[expose] public section

namespace Yamamura.DepthPrimeSize

/-- A depth budget with \(D\) clipped layers plus all excess layers. -/
theorem weighted_depth_le {ι : Type*} (s : Finset ι) (f a : ι → ℕ) (D : ℕ) :
    (∑ i ∈ s, (f i * a i)) ≤ D * (∑ i ∈ s, f i) + ∑ i ∈ s, (f i * (a i - D)) := by
  calc
    _ ≤ ∑ i ∈ s, (D * f i + f i * (a i - D)) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ f i * (D + (a i - D)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- The entire log-weighted contribution of odd slots is bounded by
the first-layer mass, regardless of the depth distribution. -/
theorem weighted_odd_le {ι : Type*} (s : Finset ι) (f a : ι → ℕ) :
    (∑ i ∈ s, (f i * (a i % 2))) ≤ ∑ i ∈ s, f i := by
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ f i * 1 := Nat.mul_le_mul_left _ (by omega)
    _ = _ := Nat.mul_one _

/-- The non-repetition terms of the even budget fit in one layer,
even if the residue weights differ. -/
theorem even_without_depth_le {ι : Type*} (s : Finset ι) (f a : ι → ℕ) :
    2 * ((∑ i ∈ s, ((a i % 2) * (f i / 2))) +
        (∑ i ∈ s, ((a i % 2) * (f i % 2))) / 2)
      ≤ ∑ i ∈ s, ((a i % 2) * f i) := by
  have point (i : ι) :
      (a i % 2) * f i = 2 * ((a i % 2) * (f i / 2)) + (a i % 2) * (f i % 2) := by
    conv_lhs => rw [show f i = 2*(f i / 2) + f i % 2 by omega]
    ring
  have hsum := Finset.sum_congr (s₁ := s) (s₂ := s) rfl (fun i _ => point i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  omega

/-- A set in a bounded interval with restricted residues has at most
one point per residue-and-quotient pair. -/
theorem card_residue_window (s r : Finset ℕ) (X M : ℕ)
    (hx : ∀ x ∈ s, x ≤ X) (hr : ∀ x ∈ s, x % M ∈ r) :
    s.card ≤ r.card * (X / M + 1) := by
  let f := fun x : ℕ => (x % M, x / M)
  calc
    _ ≤ (r.product (Finset.range (X / M + 1))).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro a ha
        apply Finset.mem_product.mpr
        exact ⟨hr a ha, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hx a ha)))⟩
      · intro a _ b _ hab
        have hmod : a % M = b % M := congrArg Prod.fst hab
        have hdiv : a / M = b / M := congrArg Prod.snd hab
        calc
          a = a % M + M * (a / M) := (Nat.mod_add_div _ _).symm
          _ = b % M + M * (b / M) := by rw [hmod, hdiv]
          _ = b := Nat.mod_add_div _ _
    _ = _ := by
      change (r ×ˢ Finset.range (X / M + 1)).card = _
      rw [Finset.card_product, Finset.card_range]

open Polynomial

/-- A Cauchy expression with zero total residue and a nonzero residue
cannot vanish at m-1 distinct points away from its m distinct poles. -/
theorem cauchy_nonvanishing {K : Type*} [Field K] {m : ℕ}
    (v w : Fin m → K) (t : Fin (m-1) → K)
    (hv : Function.Injective v) (ht : Function.Injective t)
    (ha : ∀ j i, t j ≠ v i) (hw : ∃ i, w i ≠ 0)
    (hs : ∑ i, w i = 0) :
    ¬(∀ j, ∑ i, w i / (t j - v i) = 0) := by
  classical
  intro hz
  let S : Finset (Fin m) := Finset.univ
  let Q (i : Fin m) : K[X] := ∏ j ∈ S.erase i, (X - C (v j))
  let N : K[X] := ∑ i ∈ S, (C (w i) * Q i)
  have hmon (i : Fin m) : (Q i).Monic := monic_prod_X_sub_C v (S.erase i)
  have hd (i : Fin m) : (Q i).natDegree = m-1 := by
    dsimp [Q]
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (v j))]
    simp [S, Finset.card_erase_of_mem]
  have hc (i : Fin m) : (Q i).coeff (m-1) = 1 := by
    rw [← hd i, (hmon i).coeff_natDegree]
  have hdeg : N.natDegree ≤ m-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (by simp [hd i])
  have hnc : N.coeff (m-1) = 0 := by
    simp [N, S, coeff_C_mul, hc, hs]
  have hEval (z : K) :
      N.eval z = ∑ i ∈ S, (w i * ∏ j ∈ S.erase i, (z-v j)) := by
    change (evalRingHom z) (∑ i ∈ S, (C (w i) * Q i)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
    congr 1
    · simp
    · change (evalRingHom z) (∏ j ∈ S.erase i, (X - C (v j))) = _
      rw [map_prod]
      simp
  obtain ⟨i₀, hi₀⟩ := hw
  have hn : N ≠ 0 := by
    have hval : N.eval (v i₀) ≠ 0 := by
      rw [hEval, Finset.sum_eq_single i₀]
      · apply mul_ne_zero hi₀
        exact Finset.prod_ne_zero_iff.mpr fun j hj =>
          sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 ((hv he).symm))
      · intro i hi hne
        have hmem : i₀ ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, by simp [S]⟩
        have hzero : (∏ j ∈ S.erase i, (v i₀ - v j)) = 0 :=
          Finset.prod_eq_zero hmem (sub_self _)
        simp [hzero]
      · simp [S]
    intro hb
    simp [hb] at hval
  have hlt : N.natDegree < m-1 := by
    refine lt_of_le_of_ne hdeg ?_
    intro heq
    have hlead : N.leadingCoeff = 0 := by rw [← coeff_natDegree, heq, hnc]
    exact hn (leadingCoeff_eq_zero.mp hlead)
  have hzeros (j : Fin (m-1)) : N.eval (t j) = 0 := by
    rw [hEval]
    calc
      _ = ∑ i ∈ S, ((w i / (t j-v i)) * ∏ l ∈ S, (t j-v l)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.prod_erase_mul S (fun l => t j-v l) hi]
        field_simp [sub_ne_zero.mpr (ha j i)]
      _ = _ := by
        rw [← Finset.sum_mul]
        simp [S, hz j]
  exact hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero N ht hzeros (by simpa using hlt))

/-- The rectangular fibre rows contradict the Cauchy criterion once the
wild-free fibre size reaches the number of columns.  Injective casts up
to J*m hold in the application because the characteristic exceeds J*m. -/
theorem block_rows_impossible {K : Type*} [Field K] (m J : ℕ) (α : K)
    (hm : 1 < m) (hJ : m ≤ J) (ha : α^m = 1) (ha1 : α ≠ 1)
    (hcast : ∀ a b : ℕ, a ≤ J*m → b ≤ J*m → (a : K) = (b : K) → a = b) :
    ¬(∀ i : ℕ, 0 < i → i < J →
      ∑ j : Fin m, α^j.val / ((i : K) + ((J*j.val : ℕ) : K)) = 0) := by
  intro hrows
  let v (j : Fin m) : K := -((J*j.val : ℕ) : K)
  let w (j : Fin m) : K := α^j.val
  let t (i : Fin (m-1)) : K := ((i.val+1 : ℕ) : K)
  have hv : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    have hh : J*i.val = J*j.val := by
      apply hcast
      · exact Nat.mul_le_mul_left _ i.isLt.le
      · exact Nat.mul_le_mul_left _ j.isLt.le
      · exact neg_injective hij
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < J) hh
  have ht : Function.Injective t := by
    intro i j hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have hm' : m ≤ J*m := by
      simpa using Nat.mul_le_mul_right m (by omega : 1 ≤ J)
    have hh : i.val+1 = j.val+1 := hcast _ _ (by omega) (by omega) hij
    omega
  have hav : ∀ i j, t i ≠ v j := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hmul : J*j.val + J ≤ J*m := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have hc : (((i.val+1+J*j.val : ℕ)) : K) = 0 := by
      rw [Nat.cast_add]
      change t i + (((J*j.val : ℕ)) : K) = 0
      rw [hij]
      simp [v]
    have hh := hcast (i.val+1+J*j.val) 0 (by omega) (by omega) (by simpa using hc)
    omega
  have hw : ∃ j, w j ≠ 0 := ⟨⟨0, by omega⟩, by simp [w]⟩
  have hs : ∑ j, w j = 0 := by
    simp only [w, Fin.sum_univ_eq_sum_range]
    have hg := geom_sum_mul α m
    rw [ha, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr ha1)
  apply cauchy_nonvanishing v w t hv ht hav hw hs
  intro i
  have hi := i.isLt
  simpa [t, v, w, sub_neg_eq_add] using hrows (i.val+1) (by omega) (by omega)

/-- Characteristic greater than the full grid supplies the cast hypothesis. -/
theorem block_rows_impossible_charP {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (m J : ℕ) (α : K) (hm : 1 < m) (hJ : m ≤ J) (hp : J*m < p)
    (ha : α^m = 1) (ha1 : α ≠ 1) :
    ¬(∀ i : ℕ, 0 < i → i < J →
      ∑ j : Fin m, α^j.val / ((i : K) + ((J*j.val : ℕ) : K)) = 0) := by
  apply block_rows_impossible m J α hm hJ ha ha1
  intro a b hab hbb h
  exact ((CharP.natCast_eq_natCast K p).mp h).eq_of_lt_of_lt (hab.trans_lt hp) (hbb.trans_lt hp)

end Yamamura.DepthPrimeSize
