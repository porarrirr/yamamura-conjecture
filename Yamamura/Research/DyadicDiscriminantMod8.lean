module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Block
public import Yamamura.Target
import all Yamamura.Target

/-!
# Mod-8 Dyadic Discriminant Theorem for Yamamura's Conjecture

We prove that for every `n ≥ 8` with `n ≡ 1 (mod 4)`, letting `e = ⌊log₂ n⌋ ≥ 3` and
`b = ⌊n / 2^(e - 2)⌋ ∈ {4, 5, 6, 7}`, the integer resultant
`P_n = Res(L_n * F_n, F_n', n, n - 1)` satisfies
`P_n ≡ r_b (mod 8)` where `(r_4, r_5, r_6, r_7) = (3, 7, 1, 5)`.

Consequently, `(truncatedLog n).discr` is not a rational square whenever
`n * r_b ≢ 1 (mod 8)`, covering 75% of all `n ≡ 1 (mod 4)` and 75% of all odd squares
`n = s^2` (`b ∈ {4, 5, 7}`).
-/

@[expose] public section

namespace Yamamura.Research.DyadicDiscriminantMod8

open Polynomial Matrix Finset

/-! ## Section 1: Cyclic shift matrices and Sylvester-to-circulant reduction -/

section Circulant

variable {R : Type*} [CommRing R]

/-- The `k`-step cyclic shift matrix of size `n × n`. -/
def shiftMat (n k : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if ((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + (k : ZMod n) then 1 else 0

/-- The `n × n` circulant matrix associated with a polynomial `g` of degree `≤ n`. -/
def circulantMat (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  ∑ k ∈ Finset.range (n + 1), g.coeff k • shiftMat n k

lemma shiftMat_apply (n k : ℕ) (i j : Fin n) :
    (shiftMat (R := R) n k) i j =
      if ((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + (k : ZMod n) then 1 else 0 := rfl

lemma shiftMat_zero (n : ℕ) [NeZero n] : shiftMat (R := R) n 0 = 1 := by
  ext i j
  simp only [shiftMat_apply, Nat.cast_zero, add_zero, Matrix.one_apply]
  have h : (((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n)) ↔ i = j := by
    constructor
    · intro hij
      have h1 := congrArg ZMod.val hij
      rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at h1
      exact Fin.ext h1
    · rintro rfl; rfl
  simp [h]

lemma shiftMat_mul (n a b : ℕ) [NeZero n] :
    shiftMat (R := R) n a * shiftMat (R := R) n b = shiftMat (R := R) n (a + b) := by
  ext i j
  rw [Matrix.mul_apply, shiftMat_apply]
  simp only [shiftMat_apply]
  have hbij : ∀ k : Fin n,
      (if ((i : ℕ) : ZMod n) = ((k : ℕ) : ZMod n) + (a : ZMod n) then (1 : R) else 0) *
      (if ((k : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + (b : ZMod n) then (1 : R) else 0) =
      if ((k : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + (b : ZMod n) then
        (if ((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + ((a + b : ℕ) : ZMod n) then 1 else 0)
      else 0 := by
    intro k
    by_cases hk : ((k : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + (b : ZMod n)
    · have heq : (((i : ℕ) : ZMod n) = ((k : ℕ) : ZMod n) + (a : ZMod n)) ↔
          (((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + ((a + b : ℕ) : ZMod n)) := by
        rw [hk]; push_cast; constructor <;> intro h <;> rw [h] <;> ring
      simp only [heq]
      simp only [hk, ↓reduceIte, mul_one]
    · simp [hk]
  simp_rw [hbij]
  let k₀ : Fin n := ⟨(((j : ℕ) : ZMod n) + (b : ZMod n)).val, ZMod.val_lt _⟩
  rw [Finset.sum_eq_single k₀]
  · have hk₀ : ((k₀ : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + (b : ZMod n) := by
      simp [k₀]
    simp [hk₀]
  · intro k _ hk
    have hne : ((k : ℕ) : ZMod n) ≠ ((j : ℕ) : ZMod n) + (b : ZMod n) := by
      intro heq
      apply hk
      apply Fin.ext
      have := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt k.isLt] at this
      exact this
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma shiftMat_pow (n k m : ℕ) [NeZero n] :
    (shiftMat (R := R) n k) ^ m = shiftMat (R := R) n (k * m) := by
  induction m with
  | zero => simp [shiftMat_zero]
  | succ m ih => rw [pow_succ, ih, shiftMat_mul, Nat.mul_succ]

lemma shiftMat_mod (n a b : ℕ) (h : (a : ZMod n) = (b : ZMod n)) :
    shiftMat (R := R) n a = shiftMat (R := R) n b := by
  ext i j
  simp [shiftMat_apply, h]

lemma shiftMat_det_one_of_odd {n : ℕ} (hn : n % 2 = 1) (k : ℕ) :
    (shiftMat (R := R) n k).det = 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : shiftMat (R := R) n k = (shiftMat (R := R) n 1) ^ k := by
    rw [shiftMat_pow, one_mul]
  rw [h1, Matrix.det_pow]
  suffices hdet : (shiftMat (R := R) n 1).det = 1 by rw [hdet, one_pow]
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun j => ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun j => by
        apply Fin.ext; dsimp
        have hj := j.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [show j.val + 1 + (n - 1) = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      right_inv := fun i => by
        apply Fin.ext; dsimp
        have hi := i.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [show i.val + (n - 1) + 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  have hiff : ∀ i j : Fin n,
      (((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n)) ↔ i = σ j := by
    intro i j
    constructor
    · intro h
      apply Fin.ext; dsimp [σ]
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt i.isLt] at hval
      rw [← Nat.cast_add, ZMod.val_natCast] at hval
      exact hval
    · intro h
      have hval := congrArg Fin.val h
      dsimp [σ] at hval
      rw [hval, ← Nat.cast_add, ZMod.natCast_mod]
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single σ]
  · have hprod : (∏ j : Fin n, shiftMat (R := R) n 1 (σ j) j) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      rw [shiftMat_apply]
      simp [(hiff (σ j) j).mpr rfl]
    rw [hprod]
    have hsign : Equiv.Perm.sign σ = 1 := by
      rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
      have hprod' : ∀ i : Fin n,
          ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1) =
          if i.val + 1 = n then 1 else -1 := by
        intro i
        by_cases hi : i.val + 1 = n
        · have hemp : Finset.Ioi i = ∅ := by
            ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
            exact Fin.le_def.mpr (by omega)
          simp [hi, hemp]
        · let last : Fin n := ⟨n - 1, by omega⟩
          have hlast_mem : last ∈ Finset.Ioi i := by
            simp only [Finset.mem_Ioi, Fin.lt_def, last]; omega
          rw [Finset.prod_eq_single last]
          · have hnotlt : ¬ (σ i < σ last) := by
              rw [Fin.lt_def]; dsimp [σ, last]
              rw [show n - 1 + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
              omega
            simp [hi, hnotlt]
          · intro j hj hne
            simp only [Finset.mem_Ioi, Fin.lt_def] at hj
            have hj_lt : j.val + 1 < n := by
              have := j.isLt
              have hne' : j.val ≠ n - 1 := fun h => hne (Fin.ext h)
              omega
            have hlt : σ i < σ j := by
              rw [Fin.lt_def]; dsimp [σ]
              rw [Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt (by omega)]
              omega
            simp [hlt]
          · intro h; exact (h hlast_mem).elim
      simp_rw [hprod']
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      have hcard : (Finset.univ.filter (fun i : Fin n => ¬ (i.val + 1 = n))).card = n - 1 := by
        have hcomp : Finset.univ.filter (fun i : Fin n => ¬ (i.val + 1 = n)) =
            Finset.univ.erase ⟨n - 1, by omega⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true, ne_eq, Fin.ext_iff]; omega
        rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      have heven : Even (n - 1) := ⟨n / 2, by omega⟩
      exact heven.neg_one_pow
    rw [hsign]; simp
  · intro τ _ hτ
    have hex : ∃ j : Fin n, τ j ≠ σ j := by
      by_contra hall
      push Not at hall
      exact hτ (Equiv.ext hall)
    rcases hex with ⟨j, hj⟩
    have hzero : shiftMat (R := R) n 1 (τ j) j = 0 := by
      simp only [shiftMat_apply, hiff, hj, ↓reduceIte]
    have hprod0 : (∏ i : Fin n, shiftMat (R := R) n 1 (τ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hzero
    rw [hprod0, smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Block-matrix reduction: `resultant (X^n - 1) g n n = (circulantMat n g).det`. -/
theorem resultant_X_pow_sub_one_eq_det_circulant {n : ℕ} (hn : 0 < n) (g : R[X]) :
    resultant (X ^ n - 1) g n n = (circulantMat n g).det := by
  have : NeZero n := ⟨by omega⟩
  rw [resultant, ← Matrix.det_reindex_self finSumFinEquiv.symm]
  let Glow : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j => if (j : ℕ) ≤ (i : ℕ) then g.coeff ((i : ℕ) - (j : ℕ)) else 0
  let Ghigh : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j => if (i : ℕ) ≤ (j : ℕ) then g.coeff (n + (i : ℕ) - (j : ℕ)) else 0
  have hblocks :
      (sylvester (X ^ n - 1) g n n).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks Glow (-1) Ghigh 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          finSumFinEquiv_apply_left, sylvester, Matrix.of_apply, Fin.addCases_left,
          Matrix.fromBlocks_apply₁₁, Glow, Set.mem_Icc, Fin.val_castAdd]
        have hi := i.isLt; have hj := j.isLt
        by_cases h : (j : ℕ) ≤ (i : ℕ)
        · simp [h, show (i : ℕ) ≤ (j : ℕ) + n by omega]
        · simp [h]
      | inr j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, sylvester, Matrix.of_apply,
          Fin.addCases_right, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply,
          Set.mem_Icc, Fin.val_castAdd, coeff_sub, coeff_X_pow, coeff_one]
        have hi := i.isLt; have hj := j.isLt
        by_cases hij : i = j
        · subst hij
          simp [show (i : ℕ) ≤ (i : ℕ) + n by omega, show (0 : ℕ) ≠ n by omega]
        · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
          split_ifs with h1 h2 h3
          · exfalso; omega
          · exfalso; omega
          · exfalso; omega
          · simp
          · simp
    | inr i =>
      cases j with
      | inl j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, sylvester, Matrix.of_apply,
          Fin.addCases_left, Matrix.fromBlocks_apply₂₁, Ghigh, Set.mem_Icc, Fin.val_natAdd]
        have hi := i.isLt; have hj := j.isLt
        by_cases h : (i : ℕ) ≤ (j : ℕ)
        · simp [h, show (j : ℕ) ≤ n + (i : ℕ) by omega, show n + (i : ℕ) ≤ (j : ℕ) + n by omega]
        · have h' : ¬ (n + (i : ℕ) ≤ (j : ℕ) + n) := by omega
          simp [h, h']
      | inr j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          finSumFinEquiv_apply_right, sylvester, Matrix.of_apply, Fin.addCases_right,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Set.mem_Icc, Fin.val_natAdd,
          coeff_sub, coeff_X_pow, coeff_one]
        have hi := i.isLt; have hj := j.isLt
        by_cases hij : i = j
        · subst hij
          simp [show (i : ℕ) ≤ n + (i : ℕ) by omega, show n + (i : ℕ) ≤ (i : ℕ) + n by omega,
                show n + (i : ℕ) - (i : ℕ) = n by omega, show n ≠ 0 by omega]
        · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
          split_ifs with h1 h2 h3
          · exfalso; omega
          · exfalso; omega
          · exfalso; omega
          · simp
          · rfl
  rw [hblocks]
  have hmul :
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n) (Fin n) R) 0 1 *
      Matrix.fromBlocks Glow (-1 : Matrix (Fin n) (Fin n) R) Ghigh (1 : Matrix (Fin n) (Fin n) R) =
      Matrix.fromBlocks (Glow + Ghigh) 0 Ghigh 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp
  have hdet1 : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n) (Fin n) R) 0 1).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁]; simp
  have hdet_eq : (Matrix.fromBlocks Glow (-1) Ghigh 1).det = (Glow + Ghigh).det := by
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdet1, one_mul, Matrix.det_fromBlocks_zero₁₂] at this
    rw [Matrix.det_one, mul_one] at this
    exact this
  rw [hdet_eq]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Glow, Ghigh, Matrix.of_apply, circulantMat, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, shiftMat_apply]
  have hi := i.isLt; have hj := j.isLt
  by_cases hij : i = j
  · subst hij
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    have h0n : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
    have hsum0 : ∑ k ∈ Finset.range n,
        g.coeff k * (if ((i : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) + (k : ZMod n) then (1 : R) else 0) =
        g.coeff 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        have hk' := Finset.mem_range.mp hk
        have hne : (k : ZMod n) ≠ 0 := by
          intro h0
          have := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt hk', ZMod.val_zero] at this
          exact hk0 this
        have hne' : ((i : ℕ) : ZMod n) ≠ ((i : ℕ) : ZMod n) + (k : ZMod n) := by
          intro heq; apply hne
          have := congrArg (fun x => x - ((i : ℕ) : ZMod n)) heq
          simpa using this.symm
        simp [hne']
      · intro h; exact (h (Finset.mem_range.mpr hn)).elim
    rw [hsum0, h0n]; simp
  · let d : ℕ := if (j : ℕ) < (i : ℕ) then (i : ℕ) - (j : ℕ) else n + (i : ℕ) - (j : ℕ)
    have hne : (i : ℕ) ≠ (j : ℕ) := fun e => hij (Fin.ext e)
    have hd_lt : d < n := by dsimp [d]; split_ifs <;> omega
    have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> omega
    have hd_eq : ((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + (d : ZMod n) := by
      dsimp [d]; split_ifs with h
      · rw [← Nat.cast_add, show (j : ℕ) + ((i : ℕ) - (j : ℕ)) = (i : ℕ) by omega]
      · rw [← Nat.cast_add, show (j : ℕ) + (n + (i : ℕ) - (j : ℕ)) = (i : ℕ) + n by omega,
            Nat.cast_add, ZMod.natCast_self, add_zero]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        g.coeff k * (if ((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + (k : ZMod n) then (1 : R) else 0) =
        g.coeff d := by
      rw [Finset.sum_eq_single d]
      · simp [hd_eq]
      · intro k hk hkd
        have hk' := Finset.mem_range.mp hk
        have hne_k : ((i : ℕ) : ZMod n) ≠ ((j : ℕ) : ZMod n) + (k : ZMod n) := by
          intro heq
          have hk_eq : (k : ZMod n) = (d : ZMod n) := by
            have := congrArg (fun x => x - ((j : ℕ) : ZMod n)) (hd_eq.symm.trans heq)
            simpa using this.symm
          by_cases hkn : k = n
          · subst hkn
            rw [ZMod.natCast_self] at hk_eq
            have := congrArg ZMod.val hk_eq
            rw [ZMod.val_zero, ZMod.val_natCast_of_lt hd_lt] at this
            omega
          · have := congrArg ZMod.val hk_eq
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hd_lt] at this
            exact hkd this
        simp [hne_k]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [hsum]
    by_cases hji : (j : ℕ) < (i : ℕ)
    · simp [d, hji, le_of_lt hji, not_le.mpr hji]
    · have hij' : (i : ℕ) < (j : ℕ) := by omega
      simp [d, hji, le_of_lt hij', not_le.mpr hij']

end Circulant

/-! ## Section 2: Mod-8 determinant formula for zero-diagonal `1 + 2•U + 4•V` -/

section DetMod8

/-- If a permutation `σ` moves at least 3 elements, the product of entries of `1 + 2U + 4V`
along `σ` vanishes in `ZMod 8`. -/
private lemma prod_zmod8_eq_zero_of_three_le {n : ℕ} (U V : Matrix (Fin n) (Fin n) (ZMod 8))
    (σ : Equiv.Perm (Fin n))
    (hcard : 3 ≤ (Finset.univ.filter (fun i : Fin n => σ i ≠ i)).card) :
    (∏ i : Fin n, (1 + (2 : ZMod 8) • U + (4 : ZMod 8) • V) (σ i) i) = 0 := by
  set S := Finset.univ.filter (fun i : Fin n => σ i ≠ i)
  obtain ⟨a, ha, s1, hs1_sub, ha_not, hcard1⟩ :
      ∃ a ∈ S, ∃ s1 ⊆ S, a ∉ s1 ∧ 2 ≤ s1.card := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨a, ha, S.erase a, Finset.erase_subset a S, Finset.notMem_erase a S, ?_⟩
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, s2, hs2_sub, hb_not, hcard2⟩ :
      ∃ b ∈ s1, ∃ s2 ⊆ s1, b ∉ s2 ∧ 1 ≤ s2.card := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
    refine ⟨b, hb, s1.erase b, Finset.erase_subset b s1, Finset.notMem_erase b s1, ?_⟩
    rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
  have hab : a ≠ b := fun h => ha_not (h ▸ hb)
  have hac : a ≠ c := fun h => ha_not (h ▸ hs2_sub hc)
  have hbc : b ≠ c := fun h => hb_not (h ▸ hc)
  have haS : σ a ≠ a := (Finset.mem_filter.mp ha).2
  have hbS : σ b ≠ b := (Finset.mem_filter.mp (hs1_sub hb)).2
  have hcS : σ c ≠ c := (Finset.mem_filter.mp (hs1_sub (hs2_sub hc))).2
  let A : Matrix (Fin n) (Fin n) (ZMod 8) := 1 + (2 : ZMod 8) • U + (4 : ZMod 8) • V
  have hdiv2 : ∀ x : Fin n, σ x ≠ x → ∃ r : ZMod 8, A (σ x) x = 2 * r := by
    intro x hx
    refine ⟨U (σ x) x + 2 * V (σ x) x, ?_⟩
    simp only [A, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hx,
      ↓reduceIte, zero_add]
    ring
  obtain ⟨ra, hra⟩ := hdiv2 a haS
  obtain ⟨rb, hrb⟩ := hdiv2 b hbS
  obtain ⟨rc, hrc⟩ := hdiv2 c hcS
  let T : Finset (Fin n) := {a, b, c}
  rw [← Finset.prod_mul_prod_compl T]
  have hT_prod : ∏ i ∈ T, A (σ i) i = 0 := by
    have ha_not_bc : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
    have hb_not_c : b ∉ ({c} : Finset (Fin n)) := by simp [hbc]
    change ∏ i ∈ insert a (insert b {c}), A (σ i) i = 0
    rw [Finset.prod_insert ha_not_bc, Finset.prod_insert hb_not_c, Finset.prod_singleton,
      hra, hrb, hrc]
    have h8 : (2 : ZMod 8) * 2 * 2 = 0 := by decide
    calc
      2 * ra * (2 * rb * (2 * rc)) = (2 * 2 * 2) * (ra * rb * rc) := by ring
      _ = 0 := by rw [h8, zero_mul]
  rw [hT_prod, zero_mul]

/-- A permutation cannot have support of cardinality `1`. -/
private lemma card_support_ne_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun i : Fin n => σ i ≠ i)).card ≠ 1 := by
  intro h1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have ha_mem : a ∈ Finset.univ.filter (fun i : Fin n => σ i ≠ i) := by rw [ha]; simp
  have hσa_ne : σ a ≠ a := (Finset.mem_filter.mp ha_mem).2
  have hσa_mem : σ a ∈ Finset.univ.filter (fun i : Fin n => σ i ≠ i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact hσa_ne (σ.injective h)
  rw [ha, Finset.mem_singleton] at hσa_mem
  exact hσa_ne hσa_mem

/-- A permutation with support of cardinality `2` is a transposition `Equiv.swap i j`
with `i < j`. -/
private lemma eq_swap_of_card_support_eq_two {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h2 : (Finset.univ.filter (fun i : Fin n => σ i ≠ i)).card = 2) :
    ∃ i j : Fin n, i < j ∧ σ = Equiv.swap i j := by
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp h2
  have hx_mem : x ∈ Finset.univ.filter (fun i : Fin n => σ i ≠ i) := by rw [hS]; simp
  have hy_mem : y ∈ Finset.univ.filter (fun i : Fin n => σ i ≠ i) := by rw [hS]; simp
  have hx : σ x ≠ x := (Finset.mem_filter.mp hx_mem).2
  have hy : σ y ≠ y := (Finset.mem_filter.mp hy_mem).2
  have hσx_mem : σ x ∈ ({x, y} : Finset (Fin n)) := by
    rw [← hS]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact hx (σ.injective h)
  have hσy_mem : σ y ∈ ({x, y} : Finset (Fin n)) := by
    rw [← hS]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact hy (σ.injective h)
  have hσx : σ x = y := by
    rcases Finset.mem_insert.mp hσx_mem with h | h
    · exact (hx h).elim
    · exact Finset.mem_singleton.mp h
  have hσy : σ y = x := by
    rcases Finset.mem_insert.mp hσy_mem with h | h
    · exact h
    · exact (hy (Finset.mem_singleton.mp h)).elim
  have hσ_eq : σ = Equiv.swap x y := by
    ext z
    by_cases hzx : z = x
    · subst hzx; simp [hσx]
    · by_cases hzy : z = y
      · subst hzy; simp [hσy]
      · have hz_not : z ∉ Finset.univ.filter (fun i : Fin n => σ i ≠ i) := by
          rw [hS]; simp [hzx, hzy]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hz_not
        rw [hz_not, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨x, y, hlt, hσ_eq⟩
  · exact ⟨y, x, hgt, hσ_eq.trans (Equiv.swap_comm x y)⟩

/-- Key mod-8 determinant formula for zero-diagonal perturbations `1 + 2•U + 4•V`. -/
theorem det_one_add_two_mul_add_four_mul_zmod8 {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) (ZMod 8))
    (hU : ∀ i, U i i = 0) (hV : ∀ i, V i i = 0) :
    (1 + (2 : ZMod 8) • U + (4 : ZMod 8) • V).det =
      1 + 4 * ∑ i : Fin n, ∑ j : Fin n, if i < j then U i j * U j i else 0 := by
  let A : Matrix (Fin n) (Fin n) (ZMod 8) := 1 + (2 : ZMod 8) • U + (4 : ZMod 8) • V
  have hAdiag : ∀ i, A i i = 1 := by
    intro i; simp [A, hU i, hV i]
  rw [Matrix.det_apply]
  let f : Equiv.Perm (Fin n) → ZMod 8 := fun σ => Equiv.Perm.sign σ • ∏ i, A (σ i) i
  have h1 : f 1 = 1 := by simp [f, hAdiag]
  have hswap : ∀ i j : Fin n, i < j → f (Equiv.swap i j) = 4 * (U i j * U j i) := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hne' : j ≠ i := hne.symm
    dsimp [f]
    rw [Equiv.Perm.sign_swap hne]
    let T : Finset (Fin n) := {i, j}
    rw [← Finset.prod_mul_prod_compl T]
    have hcompl : ∏ k ∈ Tᶜ, A (Equiv.swap i j k) k = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hki : k ≠ i := fun h => by simp [T, h] at hk
      have hkj : k ≠ j := fun h => by simp [T, h] at hk
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj, hAdiag]
    rw [hcompl, mul_one]
    have hi_not_j : i ∉ ({j} : Finset (Fin n)) := by simp [hne]
    change (-1 : ℤˣ) • ∏ k ∈ insert i {j}, A (Equiv.swap i j k) k = 4 * (U i j * U j i)
    rw [Finset.prod_insert hi_not_j, Finset.prod_singleton,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [A, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      hne', hne, ↓reduceIte, zero_add, Units.smul_def, Units.val_neg, Units.val_one,
      neg_one_zsmul]
    have h8 : (8 : ZMod 8) = 0 := by decide
    have h16 : (16 : ZMod 8) = 0 := by decide
    have hneg4 : -(4 : ZMod 8) = 4 := by decide
    calc
      -((2 * U j i + 4 * V j i) * (2 * U i j + 4 * V i j))
        = -(4 * (U i j * U j i)) - 8 * (U j i * V i j + V j i * U i j) - 16 * (V j i * V i j) := by ring
      _ = -(4 : ZMod 8) * (U i j * U j i) := by rw [h8, h16]; ring
      _ = 4 * (U i j * U j i) := by rw [hneg4]
  let P0 : Finset (Equiv.Perm (Fin n)) := {1}
  let P2 : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      (Finset.univ.filter (fun i : Fin n => σ i ≠ i)).card = 2)
  have hdisj : Disjoint P0 P2 := by
    rw [Finset.disjoint_singleton_left]
    simp [P2]
  have hrest : ∀ σ ∈ (P0 ∪ P2)ᶜ, f σ = 0 := by
    intro σ hσ
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or, P0, P2] at hσ
    rcases hσ with ⟨hσ1, hcard2⟩
    set c := (Finset.univ.filter (fun i : Fin n => σ i ≠ i)).card
    have hc0 : c ≠ 0 := by
      intro h0
      apply hσ1
      apply Equiv.ext
      intro i
      have hi : i ∉ Finset.univ.filter (fun i : Fin n => σ i ≠ i) := by
        rw [Finset.card_eq_zero.mp h0]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact hi
    have hc1 : c ≠ 1 := card_support_ne_one σ
    have hc3 : 3 ≤ c := by omega
    dsimp [f]
    rw [prod_zmod8_eq_zero_of_three_le U V σ hc3, smul_zero]
  have hsplit : ∑ σ : Equiv.Perm (Fin n), f σ = ∑ σ ∈ P0 ∪ P2, f σ := by
    rw [← Finset.sum_add_sum_compl (P0 ∪ P2)]
    rw [Finset.sum_eq_zero hrest, add_zero]
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, h1]
  congr 1
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  have hsum_pairs :
      ∑ p ∈ pairs, 4 * (U p.1 p.2 * U p.2 p.1) = ∑ σ ∈ P2, f σ := by
    refine Finset.sum_bij (fun p _ => Equiv.swap p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := ne_of_lt hlt
      simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsupp : Finset.univ.filter (fun k : Fin n => Equiv.swap p.1 p.2 k ≠ k) = {p.1, p.2} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hnot
          push Not at hnot
          exact hk (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
        · rintro (rfl | rfl)
          · simp [hne.symm]
          · simp [hne]
      rw [hsupp, Finset.card_pair hne]
    · intro p hp q hq heq
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hsupp_eq : ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := by
        ext k
        have hiff : ∀ a b : Fin n, a ≠ b →
            (k ∈ ({a, b} : Finset (Fin n)) ↔ Equiv.swap a b k ≠ k) := by
          intro a b hab
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl) <;> simp [hab, hab.symm]
          · intro hk; by_contra hnot; push Not at hnot
            exact hk (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
        rw [hiff p.1 p.2 (ne_of_lt hp_lt), hiff q.1 q.2 (ne_of_lt hq_lt), heq]
      have hp1_mem : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← hsupp_eq]; simp
      have hp2_mem : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← hsupp_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_mem hp2_mem
      rcases hp1_mem with h1 | h1 <;> rcases hp2_mem with h2 | h2
      · exfalso; exact ne_of_lt hp_lt (h1.trans h2.symm)
      · exact Prod.ext h1 h2
      · exfalso; exact absurd (h1 ▸ h2 ▸ hp_lt) (not_lt_of_gt hq_lt)
      · exfalso; exact ne_of_lt hp_lt (h1.trans h2.symm)
    · intro σ hσ
      have h2 := (Finset.mem_filter.mp hσ).2
      obtain ⟨i, j, hij, rfl⟩ := eq_swap_of_card_support_eq_two σ h2
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    · intro p hp
      exact (hswap p.1 p.2 (Finset.mem_filter.mp hp).2).symm
  rw [← hsum_pairs]
  have hprod_sum :
      ∑ p ∈ pairs, 4 * (U p.1 p.2 * U p.2 p.1) =
      4 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
        if p.1 < p.2 then U p.1 p.2 * U p.2 p.1 else 0 := by
    rw [← Finset.mul_sum, Finset.sum_filter]
  rw [hprod_sum]
  congr 1
  rw [← Finset.univ_product_univ, Finset.sum_product]

end DetMod8

/-! ## Section 3: Circulant determinants of the mod-8 dyadic polynomials -/

section DyadicCirculant

lemma circulantMat_add {R : Type*} [CommRing R] (n : ℕ) (f g : R[X]) :
    circulantMat n (f + g) = circulantMat n f + circulantMat n g := by
  simp only [circulantMat, coeff_add, add_smul, Finset.sum_add_distrib]

lemma circulantMat_C_mul {R : Type*} [CommRing R] (n : ℕ) (c : R) (g : R[X]) :
    circulantMat n (C c * g) = c • circulantMat n g := by
  simp only [circulantMat, coeff_C_mul, mul_smul, Finset.smul_sum]

lemma circulantMat_X_pow {R : Type*} [CommRing R] (n k : ℕ) (hk : k ≤ n) :
    circulantMat (R := R) n (X ^ k) = shiftMat n k := by
  simp only [circulantMat, coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim

/-- The mod-8 leading-quarter dyadic polynomial `h_b(X^m)` for `b ∈ {4, 5, 6, 7}`. -/
noncomputable def dyadicPolyMod8 (m : ℕ) : ℕ → (ZMod 8)[X]
  | 4 => C 4 * X ^ m + C 2 * X ^ (2 * m) + C 4 * X ^ (3 * m) + X ^ (4 * m)
  | 5 => C 4 * X ^ m + C 2 * X ^ (2 * m) + C 4 * X ^ (3 * m) + X ^ (4 * m) + C 4 * X ^ (5 * m)
  | 6 => C 4 * X ^ m + C 2 * X ^ (2 * m) + C 4 * X ^ (3 * m) + X ^ (4 * m) + C 4 * X ^ (5 * m) +
         C 6 * X ^ (6 * m)
  | _ => C 4 * X ^ m + C 2 * X ^ (2 * m) + C 4 * X ^ (3 * m) + X ^ (4 * m) + C 4 * X ^ (5 * m) +
         C 6 * X ^ (6 * m) + C 4 * X ^ (7 * m)

lemma eval_one_dyadicPolyMod8 (m b : ℕ) (hb4 : 4 ≤ b) (hb7 : b ≤ 7) :
    (dyadicPolyMod8 m b).eval 1 =
      match b with
      | 4 => 3
      | 5 => 7
      | 6 => 5
      | _ => 1 := by
  interval_cases b <;> simp [dyadicPolyMod8] <;> decide

private lemma shiftMat_diag_zero {R : Type*} [CommRing R] {n k : ℕ}
    (hk : ((k : ℕ) : ZMod n) ≠ 0) (i : Fin n) :
    shiftMat (R := R) n k i i = 0 := by
  rw [shiftMat_apply]
  have hne : ((i : ℕ) : ZMod n) ≠ ((i : ℕ) : ZMod n) + (k : ZMod n) := by
    intro h
    apply hk
    have := congrArg (fun x => x - ((i : ℕ) : ZMod n)) h.symm
    simpa using this
  simp [hne]

private lemma zmod_mul_ne_zero_of_coprime {n m c : ℕ} (hc0 : 0 < c) (hcn : c < n)
    (hcop : Nat.Coprime m n) :
    ((c * m : ℕ) : ZMod n) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  have hdvd : n ∣ c := hcop.symm.dvd_of_dvd_mul_right h0
  have hle : n ≤ c := Nat.le_of_dvd hc0 hdvd
  omega

private lemma shift_offset_four_eq_zero {n m : ℕ} (hn : 0 < n) :
    (((n - (4 * m) % n) + 4 * m : ℕ) : ZMod n) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  refine ⟨1 + (4 * m) / n, ?_⟩
  have hdiv := Nat.div_add_mod (4 * m) n
  have hlt : (4 * m) % n < n := Nat.mod_lt _ hn
  rw [Nat.mul_add, mul_one]; omega

private lemma shift_offset_ne_zero {n m k : ℕ} (hn : 9 ≤ n) (hcop : Nat.Coprime m n)
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hk4 : k ≠ 4) :
    (((n - (4 * m) % n) + k * m : ℕ) : ZMod n) ≠ 0 := by
  intro h0
  have h4 := shift_offset_four_eq_zero (n := n) (m := m) (by omega)
  by_cases hlt : k < 4
  · have hdiff : (((4 - k) * m : ℕ) : ZMod n) = 0 := by
      have hnat : (n - (4 * m) % n) + k * m + (4 - k) * m = (n - (4 * m) % n) + 4 * m := by
        have : k * m + (4 - k) * m = 4 * m := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
        omega
      have hcast := congrArg (Nat.cast (R := ZMod n)) hnat
      rw [Nat.cast_add, h0, zero_add] at hcast
      exact hcast.trans h4
    exact zmod_mul_ne_zero_of_coprime (by omega) (by omega) hcop hdiff
  · have hdiff : (((k - 4) * m : ℕ) : ZMod n) = 0 := by
      have hnat : (n - (4 * m) % n) + 4 * m + (k - 4) * m = (n - (4 * m) % n) + k * m := by
        have : 4 * m + (k - 4) * m = k * m := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
        omega
      have hcast := congrArg (Nat.cast (R := ZMod n)) hnat
      rw [Nat.cast_add, h4, zero_add] at hcast
      exact hcast.trans h0
    exact zmod_mul_ne_zero_of_coprime (by omega) (by omega) hcop hdiff

private lemma shiftMat_two_step_prod_zero {n m : ℕ} (hn : 9 ≤ n) (hcop : Nat.Coprime m n)
    (i j : Fin n) :
    let s := n - (4 * m) % n
    shiftMat (R := ZMod 8) n (s + 2 * m) i j * shiftMat (R := ZMod 8) n (s + 2 * m) j i = 0 := by
  intro s
  simp only [shiftMat_apply]
  split_ifs with h1 h2
  · exfalso
    have hsum : ((2 * (s + 2 * m) : ℕ) : ZMod n) = 0 := by
      have hadd := congrArg₂ (· + ·) h1 h2
      have hring : ((i : ℕ) : ZMod n) + ((j : ℕ) : ZMod n) =
          ((i : ℕ) : ZMod n) + ((j : ℕ) : ZMod n) + (((s + 2 * m : ℕ) : ZMod n) + ((s + 2 * m : ℕ) : ZMod n)) := by
        linear_combination hadd
      have h2s : ((s + 2 * m : ℕ) : ZMod n) + ((s + 2 * m : ℕ) : ZMod n) = 0 := by
        linear_combination -hring
      simpa [two_mul, Nat.cast_add] using h2s
    have h4 := shift_offset_four_eq_zero (n := n) (m := m) (by omega)
    have h4m : ((4 * m : ℕ) : ZMod n) = 0 := by
      have hnat : 2 * (s + 2 * m) + 4 * m = 2 * (s + 4 * m) := by omega
      have h4' : ((2 * (s + 4 * m) : ℕ) : ZMod n) = 0 := by rw [Nat.cast_mul, h4, mul_zero]
      have hcast := congrArg (Nat.cast (R := ZMod n)) hnat
      rw [Nat.cast_add, hsum, zero_add, h4'] at hcast
      exact hcast
    exact zmod_mul_ne_zero_of_coprime (by omega) (by omega) hcop h4m
  · simp
  · simp
  · simp

private lemma shiftMat_six_step_prod_zero {n m : ℕ} (hn : 9 ≤ n) (hcop : Nat.Coprime m n)
    (i j : Fin n) :
    let s := n - (4 * m) % n
    shiftMat (R := ZMod 8) n (s + 6 * m) i j * shiftMat (R := ZMod 8) n (s + 6 * m) j i = 0 := by
  intro s
  simp only [shiftMat_apply]
  split_ifs with h1 h2
  · exfalso
    have hsum : ((2 * (s + 6 * m) : ℕ) : ZMod n) = 0 := by
      have hadd := congrArg₂ (· + ·) h1 h2
      have h2s : ((s + 6 * m : ℕ) : ZMod n) + ((s + 6 * m : ℕ) : ZMod n) = 0 := by
        linear_combination -hadd
      simpa [two_mul, Nat.cast_add] using h2s
    have h4 := shift_offset_four_eq_zero (n := n) (m := m) (by omega)
    have h4m : ((4 * m : ℕ) : ZMod n) = 0 := by
      have hnat : 2 * (s + 4 * m) + 4 * m = 2 * (s + 6 * m) := by omega
      have hcast := congrArg (Nat.cast (R := ZMod n)) hnat
      rw [Nat.cast_add, Nat.cast_mul, h4, mul_zero, zero_add, hsum] at hcast
      exact hcast
    exact zmod_mul_ne_zero_of_coprime (by omega) (by omega) hcop h4m
  · simp
  · simp
  · simp

private lemma sum_edges_two_six_mod8 {n m : ℕ} (hn : 9 ≤ n) (hodd : n % 2 = 1)
    (hcop : Nat.Coprime m n) :
    let s := n - (4 * m) % n
    let U : Matrix (Fin n) (Fin n) (ZMod 8) :=
      shiftMat n (s + 2 * m) + (3 : ZMod 8) • shiftMat n (s + 6 * m)
    (1 : ZMod 8) + 4 * ∑ i : Fin n, ∑ j : Fin n, (if i < j then U i j * U j i else 0) = 5 := by
  intro s U
  have : NeZero n := ⟨by omega⟩
  have h4 := shift_offset_four_eq_zero (n := n) (m := m) (by omega)
  have hs2 : ((s + 2 * m : ℕ) : ZMod n) = -((2 * m : ℕ) : ZMod n) := by
    have hnat : (s + 2 * m) + 2 * m = s + 4 * m := by omega
    have hcast := congrArg (Nat.cast (R := ZMod n)) hnat
    rw [Nat.cast_add, h4] at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hs6 : ((s + 6 * m : ℕ) : ZMod n) = ((2 * m : ℕ) : ZMod n) := by
    have hnat : (s + 4 * m) + 2 * m = s + 6 * m := by omega
    have hcast := congrArg (Nat.cast (R := ZMod n)) hnat
    rw [Nat.cast_add, h4, zero_add] at hcast
    exact hcast.symm
  have h2m_ne : ((2 * m : ℕ) : ZMod n) ≠ 0 :=
    zmod_mul_ne_zero_of_coprime (by omega) (by omega) hcop
  have h4m_ne : ((4 * m : ℕ) : ZMod n) ≠ 0 :=
    zmod_mul_ne_zero_of_coprime (by omega) (by omega) hcop
  have hU_entry : ∀ i j : Fin n,
      U i j * U j i =
        if ((i : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) ∨
           ((j : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((i : ℕ) : ZMod n)
        then 3 else 0 := by
    intro i j
    have hAA := shiftMat_two_step_prod_zero hn hcop i j
    have hBB := shiftMat_six_step_prod_zero hn hcop i j
    have hexpand : U i j * U j i =
        shiftMat (R := ZMod 8) n (s + 2 * m) i j * shiftMat n (s + 2 * m) j i +
        3 * (shiftMat (R := ZMod 8) n (s + 2 * m) i j * shiftMat n (s + 6 * m) j i +
             shiftMat (R := ZMod 8) n (s + 6 * m) i j * shiftMat n (s + 2 * m) j i) +
        9 * (shiftMat (R := ZMod 8) n (s + 6 * m) i j * shiftMat n (s + 6 * m) j i) := by
      simp only [U, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexpand, hAA, hBB, zero_add, mul_zero, add_zero]
    simp only [shiftMat_apply, hs2, hs6]
    have hiff1 : (((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + -((2 * m : ℕ) : ZMod n)) ↔
        (((i : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((j : ℕ) : ZMod n)) := by
      constructor <;> intro h <;> linear_combination h
    have hiff2 : (((j : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n)) ↔
        (((i : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((j : ℕ) : ZMod n)) := by
      constructor <;> intro h <;> linear_combination -h
    have hiff3 : (((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n)) ↔
        (((j : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((i : ℕ) : ZMod n)) := by
      constructor <;> intro h <;> linear_combination -h
    have hiff4 : (((j : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) + -((2 * m : ℕ) : ZMod n)) ↔
        (((j : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((i : ℕ) : ZMod n)) := by
      constructor <;> intro h <;> linear_combination h
    simp only [hiff1, hiff2, hiff3, hiff4]
    by_cases hp : ((i : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((j : ℕ) : ZMod n)
    · have hnotq : ¬ (((j : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((i : ℕ) : ZMod n)) := by
        intro hq
        apply h4m_ne
        have : ((2 * m : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = 0 := by
          linear_combination hp + hq
        rw [← Nat.cast_add, show 2 * m + 2 * m = 4 * m by omega] at this
        exact this
      simp only [hp, hnotq, ↓reduceIte, or_false, add_zero, mul_one, mul_zero]
    · by_cases hq : ((j : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((i : ℕ) : ZMod n)
      · simp only [hp, hq, ↓reduceIte, or_true, zero_add, mul_one, mul_zero]
      · simp only [hp, hq, ↓reduceIte, or_self, add_zero, mul_zero]
  simp_rw [hU_entry]
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧
      (((p.1 : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((p.2 : ℕ) : ZMod n) ∨
       ((p.2 : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((p.1 : ℕ) : ZMod n)))
  have hsum_eq :
      ∑ i : Fin n, ∑ j : Fin n,
        (if i < j then
          (if ((i : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) ∨
              ((j : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = ((i : ℕ) : ZMod n)
           then (3 : ZMod 8) else 0)
         else 0) =
      ∑ _p ∈ E, (3 : ZMod 8) := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h1 : p.1 < p.2 <;> simp [h1]
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
  let step : Fin n → Fin n := fun i => ⟨(i.val + 2 * m) % n, Nat.mod_lt _ (by omega)⟩
  have hstep_cast : ∀ i : Fin n,
      ((step i : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) := by
    intro i; dsimp [step]; rw [ZMod.natCast_mod, Nat.cast_add]
  have hstep_ne : ∀ i : Fin n, i ≠ step i := by
    intro i h
    apply h2m_ne
    have := congrArg (fun x : Fin n => ((x : ℕ) : ZMod n)) h
    rw [hstep_cast] at this
    linear_combination -this
  have hcardE : E.card = n := by
    suffices h : (Finset.univ : Finset (Fin n)).card = E.card by
      rw [← h, Finset.card_univ, Fintype.card_fin]
    refine Finset.card_bij (fun i _ => (min i (step i), max i (step i))) ?_ ?_ ?_
    · intro i _
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_gt_of_ne (hstep_ne i) with hlt | hgt
      · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        exact ⟨hlt, Or.inl (hstep_cast i).symm⟩
      · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
        exact ⟨hgt, Or.inr (hstep_cast i).symm⟩
    · intro i _ k _ heq
      have hmin := congrArg Prod.fst heq
      have hmax := congrArg Prod.snd heq
      dsimp at hmin hmax
      rcases lt_or_gt_of_ne (hstep_ne i) with hi | hi <;>
        rcases lt_or_gt_of_ne (hstep_ne k) with hk | hk
      · rw [min_eq_left (le_of_lt hi), min_eq_left (le_of_lt hk)] at hmin; exact hmin
      · rw [min_eq_left (le_of_lt hi), min_eq_right (le_of_lt hk)] at hmin
        rw [max_eq_right (le_of_lt hi), max_eq_left (le_of_lt hk)] at hmax
        exfalso; apply h4m_ne
        have h1 := congrArg (fun x : Fin n => ((x : ℕ) : ZMod n)) hmin
        have h2 := congrArg (fun x : Fin n => ((x : ℕ) : ZMod n)) hmax
        rw [hstep_cast] at h1 h2
        have : ((2 * m : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = 0 := by linear_combination h2 - h1
        rw [← Nat.cast_add, show 2 * m + 2 * m = 4 * m by omega] at this
        exact this
      · rw [min_eq_right (le_of_lt hi), min_eq_left (le_of_lt hk)] at hmin
        rw [max_eq_left (le_of_lt hi), max_eq_right (le_of_lt hk)] at hmax
        exfalso; apply h4m_ne
        have h1 := congrArg (fun x : Fin n => ((x : ℕ) : ZMod n)) hmin
        have h2 := congrArg (fun x : Fin n => ((x : ℕ) : ZMod n)) hmax
        rw [hstep_cast] at h1 h2
        have : ((2 * m : ℕ) : ZMod n) + ((2 * m : ℕ) : ZMod n) = 0 := by linear_combination h1 - h2
        rw [← Nat.cast_add, show 2 * m + 2 * m = 4 * m by omega] at this
        exact this
      · rw [max_eq_left (le_of_lt hi), max_eq_left (le_of_lt hk)] at hmax; exact hmax
    · intro p hp
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hlt, h1 | h2⟩
      · refine ⟨p.1, Finset.mem_univ _, ?_⟩
        have hsp : step p.1 = p.2 := by
          apply Fin.ext
          have hc : ((step p.1 : ℕ) : ZMod n) = ((p.2 : ℕ) : ZMod n) := by
            rw [hstep_cast, h1]
          have hv := congrArg ZMod.val hc
          rw [ZMod.val_natCast_of_lt (step p.1).isLt, ZMod.val_natCast_of_lt p.2.isLt] at hv
          exact hv
        rw [hsp, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      · refine ⟨p.2, Finset.mem_univ _, ?_⟩
        have hsp : step p.2 = p.1 := by
          apply Fin.ext
          have hc : ((step p.2 : ℕ) : ZMod n) = ((p.1 : ℕ) : ZMod n) := by
            rw [hstep_cast, h2]
          have hv := congrArg ZMod.val hc
          rw [ZMod.val_natCast_of_lt (step p.2).isLt, ZMod.val_natCast_of_lt p.1.isLt] at hv
          exact hv
        rw [hsp, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
  rw [hcardE]
  have h4n : (4 : ZMod 8) * (n : ZMod 8) = 4 := by
    have hdecomp : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hdecomp]
    push_cast
    have h8 : (4 : ZMod 8) * 2 = 0 := by decide
    calc
      (4 : ZMod 8) * (2 * ((n / 2 : ℕ) : ZMod 8) + 1)
        = (4 * 2) * ((n / 2 : ℕ) : ZMod 8) + 4 := by ring
      _ = 4 := by rw [h8]; ring
  calc
    (1 : ZMod 8) + 4 * ((n : ZMod 8) * 3) = 1 + (4 * (n : ZMod 8)) * 3 := by ring
    _ = 1 + 4 * 3 := by rw [h4n]
    _ = 5 := by decide

/-- Determinant of the circulant matrix of `dyadicPolyMod8 m b` over `ZMod 8`. -/
theorem det_circulantMat_dyadicPolyMod8 {n m b : ℕ} (hn : 9 ≤ n) (hodd : n % 2 = 1)
    (hcop : Nat.Coprime m n) (hb4 : 4 ≤ b) (hb7 : b ≤ 7) (hbm : b * m ≤ n) :
    (circulantMat n (dyadicPolyMod8 m b)).det =
      if b ≤ 5 then 1 else 5 := by
  have : NeZero n := ⟨by omega⟩
  let s : ℕ := n - (4 * m) % n
  have hdet_s : (shiftMat (R := ZMod 8) n s).det = 1 := shiftMat_det_one_of_odd hodd s
  have hmul_det :
      (circulantMat n (dyadicPolyMod8 m b)).det =
      (shiftMat (R := ZMod 8) n s * circulantMat n (dyadicPolyMod8 m b)).det := by
    rw [Matrix.det_mul, hdet_s, one_mul]
  rw [hmul_det]
  have hs4 : shiftMat (R := ZMod 8) n (s + 4 * m) = 1 := by
    rw [← shiftMat_zero (R := ZMod 8) n]
    exact shiftMat_mod n (s + 4 * m) 0 (by simpa using shift_offset_four_eq_zero (n := n) (m := m) (by omega))
  have hdiag : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → k ≠ 4 →
      ∀ i : Fin n, shiftMat (R := ZMod 8) n (s + k * m) i i = 0 := fun k hk1 hk7 hk4 i =>
    shiftMat_diag_zero (shift_offset_ne_zero hn hcop hk1 hk7 hk4) i
  have hdiag1 : ∀ i : Fin n, shiftMat (R := ZMod 8) n (s + m) i i = 0 := by
    simpa [one_mul] using hdiag 1 (by omega) (by omega) (by omega)
  interval_cases b
  · -- b = 4
    have hform : shiftMat (R := ZMod 8) n s * circulantMat n (dyadicPolyMod8 m 4) =
        1 + (2 : ZMod 8) • shiftMat n (s + 2 * m) +
        (4 : ZMod 8) • (shiftMat n (s + 1 * m) + shiftMat n (s + 3 * m)) := by
      simp only [dyadicPolyMod8, circulantMat_add, circulantMat_C_mul,
        circulantMat_X_pow n m (by omega),
        circulantMat_X_pow n (2 * m) (by omega), circulantMat_X_pow n (3 * m) (by omega),
        circulantMat_X_pow n (4 * m) (by omega),
        Matrix.mul_add, Matrix.mul_smul, shiftMat_mul, hs4, one_mul, smul_add]
      abel
    rw [hform, det_one_add_two_mul_add_four_mul_zmod8]
    · simp only [show 4 ≤ 5 by omega, ↓reduceIte]
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n,
          (if i < j then shiftMat (R := ZMod 8) n (s + 2 * m) i j *
                         shiftMat (R := ZMod 8) n (s + 2 * m) j i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        rw [shiftMat_two_step_prod_zero hn hcop]; simp
      rw [hsum0, mul_zero, add_zero]
    · exact hdiag 2 (by omega) (by omega) (by omega)
    · intro i; simp [hdiag1 i,
                     hdiag 3 (by omega) (by omega) (by omega) i]
  · -- b = 5
    have hform : shiftMat (R := ZMod 8) n s * circulantMat n (dyadicPolyMod8 m 5) =
        1 + (2 : ZMod 8) • shiftMat n (s + 2 * m) +
        (4 : ZMod 8) • (shiftMat n (s + 1 * m) + shiftMat n (s + 3 * m) + shiftMat n (s + 5 * m)) := by
      simp only [dyadicPolyMod8, circulantMat_add, circulantMat_C_mul,
        circulantMat_X_pow n m (by omega), circulantMat_X_pow n (2 * m) (by omega),
        circulantMat_X_pow n (3 * m) (by omega), circulantMat_X_pow n (4 * m) (by omega),
        circulantMat_X_pow n (5 * m) (by omega),
        Matrix.mul_add, Matrix.mul_smul, shiftMat_mul, hs4, one_mul, smul_add]
      abel
    rw [hform, det_one_add_two_mul_add_four_mul_zmod8]
    · simp only [le_refl, ↓reduceIte]
      have hsum0 : ∑ i : Fin n, ∑ j : Fin n,
          (if i < j then shiftMat (R := ZMod 8) n (s + 2 * m) i j *
                         shiftMat (R := ZMod 8) n (s + 2 * m) j i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        rw [shiftMat_two_step_prod_zero hn hcop]; simp
      rw [hsum0, mul_zero, add_zero]
    · exact hdiag 2 (by omega) (by omega) (by omega)
    · intro i; simp [hdiag1 i,
                     hdiag 3 (by omega) (by omega) (by omega) i,
                     hdiag 5 (by omega) (by omega) (by omega) i]
  · -- b = 6
    have h6 : (6 : ZMod 8) = 2 * 3 := by decide
    have hform : shiftMat (R := ZMod 8) n s * circulantMat n (dyadicPolyMod8 m 6) =
        1 + (2 : ZMod 8) • (shiftMat n (s + 2 * m) + (3 : ZMod 8) • shiftMat n (s + 6 * m)) +
        (4 : ZMod 8) • (shiftMat n (s + 1 * m) + shiftMat n (s + 3 * m) + shiftMat n (s + 5 * m)) := by
      simp only [dyadicPolyMod8, circulantMat_add, circulantMat_C_mul,
        circulantMat_X_pow n m (by omega), circulantMat_X_pow n (2 * m) (by omega),
        circulantMat_X_pow n (3 * m) (by omega), circulantMat_X_pow n (4 * m) (by omega),
        circulantMat_X_pow n (5 * m) (by omega), circulantMat_X_pow n (6 * m) (by omega),
        Matrix.mul_add, Matrix.mul_smul, shiftMat_mul, hs4, one_mul, smul_add, smul_smul, h6]
      abel
    rw [hform, det_one_add_two_mul_add_four_mul_zmod8]
    · exact sum_edges_two_six_mod8 hn hodd hcop
    · intro i; simp [hdiag 2 (by omega) (by omega) (by omega) i,
                     hdiag 6 (by omega) (by omega) (by omega) i]
    · intro i; simp [hdiag1 i,
                     hdiag 3 (by omega) (by omega) (by omega) i,
                     hdiag 5 (by omega) (by omega) (by omega) i]
  · -- b = 7
    have h6 : (6 : ZMod 8) = 2 * 3 := by decide
    have hform : shiftMat (R := ZMod 8) n s * circulantMat n (dyadicPolyMod8 m 7) =
        1 + (2 : ZMod 8) • (shiftMat n (s + 2 * m) + (3 : ZMod 8) • shiftMat n (s + 6 * m)) +
        (4 : ZMod 8) • (shiftMat n (s + 1 * m) + shiftMat n (s + 3 * m) +
                        shiftMat n (s + 5 * m) + shiftMat n (s + 7 * m)) := by
      simp only [dyadicPolyMod8, circulantMat_add, circulantMat_C_mul,
        circulantMat_X_pow n m (by omega), circulantMat_X_pow n (2 * m) (by omega),
        circulantMat_X_pow n (3 * m) (by omega), circulantMat_X_pow n (4 * m) (by omega),
        circulantMat_X_pow n (5 * m) (by omega), circulantMat_X_pow n (6 * m) (by omega),
        circulantMat_X_pow n (7 * m) (by omega),
        Matrix.mul_add, Matrix.mul_smul, shiftMat_mul, hs4, one_mul, smul_add, smul_smul, h6]
      abel
    rw [hform, det_one_add_two_mul_add_four_mul_zmod8]
    · exact sum_edges_two_six_mod8 hn hodd hcop
    · intro i; simp [hdiag 2 (by omega) (by omega) (by omega) i,
                     hdiag 6 (by omega) (by omega) (by omega) i]
    · intro i; simp [hdiag1 i,
                     hdiag 3 (by omega) (by omega) (by omega) i,
                     hdiag 5 (by omega) (by omega) (by omega) i,
                     hdiag 7 (by omega) (by omega) (by omega) i]

end DyadicCirculant

/-! ## Section 4: Integer scaling `L_n`, `G_n`, and mod-8 reduction -/

section IntegerScaling

/-- `L n = lcm(1, 2, ..., n)`. -/
def L (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

/-- `G n = L n * truncatedLog n` cleared of denominators in `ℤ[X]`. -/
noncomputable def G (n : ℕ) : ℤ[X] :=
  C (L n : ℤ) + ∑ k ∈ Finset.Icc 1 n, C ((L n / k : ℕ) : ℤ) * X ^ k

/-- `Q n = 1 + X + ... + X^(n-1) = (truncatedLog n)'` in `ℤ[X]`. -/
noncomputable def Q (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range n, X ^ k

lemma dvd_L {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ L n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

private lemma finset_lcm_ne_zero {s : Finset ℕ} (hs : ∀ x ∈ s, x ≠ 0) : s.lcm id ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_ne_zero (hs a (Finset.mem_insert_self a t))
      (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))

lemma L_pos (n : ℕ) : 0 < L n := by
  apply Nat.pos_of_ne_zero
  apply finset_lcm_ne_zero
  intro x hx
  have := (Finset.mem_Icc.mp hx).1
  omega

private lemma two_pow_dvd_finset_lcm {s : Finset ℕ} {r : ℕ} (hr : 1 ≤ r)
    (hs : ∀ x ∈ s, x ≠ 0) (hdvd : 2 ^ r ∣ s.lcm id) :
    ∃ x ∈ s, 2 ^ r ∣ x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    have h2 : 2 ≤ 2 ^ r := le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hr)
    omega
  | @insert a t hat ih =>
    rw [Finset.lcm_insert] at hdvd
    change 2 ^ r ∣ Nat.lcm a (t.lcm id) at hdvd
    have ha0 : a ≠ 0 := hs a (Finset.mem_insert_self a t)
    have ht0 : t.lcm id ≠ 0 := finset_lcm_ne_zero (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    have hlcm0 : Nat.lcm a (t.lcm id) ≠ 0 := Nat.lcm_ne_zero ha0 ht0
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hlcm0,
      Nat.factorization_lcm ha0 ht0, Finsupp.sup_apply] at hdvd
    rcases le_sup_iff.mp hdvd with h1 | h2
    · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha0).mpr h1
    · have h2' : 2 ^ r ∣ t.lcm id :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ht0).mpr h2
      obtain ⟨x, hx, hxd⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)) h2'
      exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩

lemma two_pow_log_dvd_L {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.log 2 n ∣ L n :=
  dvd_L Nat.one_le_two_pow (Nat.pow_log_le_self 2 (by omega))

lemma not_two_pow_succ_log_dvd_L (n : ℕ) : ¬ 2 ^ (Nat.log 2 n + 1) ∣ L n := by
  intro hdvd
  obtain ⟨x, hx, hxd⟩ := two_pow_dvd_finset_lcm (by omega)
    (fun x hx => by have := (Finset.mem_Icc.mp hx).1; omega) hdvd
  have hx1 := (Finset.mem_Icc.mp hx).1
  have hxn := (Finset.mem_Icc.mp hx).2
  have hle : 2 ^ (Nat.log 2 n + 1) ≤ x := Nat.le_of_dvd (by omega) hxd
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  omega

lemma L_factorization_two {n : ℕ} (hn : 1 ≤ n) : (L n).factorization 2 = Nat.log 2 n := by
  have hL0 : L n ≠ 0 := (L_pos n).ne'
  have hge : Nat.log 2 n ≤ (L n).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hL0).mp (two_pow_log_dvd_L hn)
  have hlt : ¬ Nat.log 2 n + 1 ≤ (L n).factorization 2 := fun h =>
    not_two_pow_succ_log_dvd_L n
      ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hL0).mpr h)
  omega

lemma L_div_two_pow_odd {n : ℕ} (hn : 1 ≤ n) : (L n / 2 ^ Nat.log 2 n) % 2 = 1 := by
  set e := Nat.log 2 n
  have hdvd : 2 ^ e ∣ L n := two_pow_log_dvd_L hn
  have hnot : ¬ 2 ^ (e + 1) ∣ L n := not_two_pow_succ_log_dvd_L n
  by_contra h
  have heven : 2 ∣ L n / 2 ^ e := Nat.dvd_of_mod_eq_zero (by omega)
  rcases heven with ⟨q, hq⟩
  apply hnot
  refine ⟨q, ?_⟩
  have hmul : 2 ^ e * (L n / 2 ^ e) = L n := Nat.mul_div_cancel' hdvd
  rw [hq] at hmul
  rw [pow_succ]
  linarith

private def dyadicCoeffMod8 : ℕ → ZMod 8
  | 1 => 4
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | 5 => 4
  | 6 => 6
  | _ => 4

private lemma zmod8_coeff_of_mul_eq {a j q : ℕ} (hj1 : 1 ≤ j) (hj7 : j ≤ 7)
    (heq : j * q = 4 * a) :
    (q : ZMod 8) = dyadicCoeffMod8 j * (a : ZMod 8) := by
  interval_cases j <;> dsimp [dyadicCoeffMod8]
  · have hq : q = 4 * a := by omega
    rw [hq]; push_cast; ring
  · have hq : q = 2 * a := by omega
    rw [hq]; push_cast; ring
  · have hcast : ((3 * q : ℕ) : ZMod 8) = ((4 * a : ℕ) : ZMod 8) :=
      congrArg (Nat.cast (R := ZMod 8)) heq
    push_cast at hcast
    have hmul := congrArg (fun x : ZMod 8 => (3 : ZMod 8) * x) hcast
    have h33 : (3 : ZMod 8) * 3 = 1 := by decide
    have h34 : (3 : ZMod 8) * 4 = 4 := by decide
    calc
      (q : ZMod 8) = (3 * 3) * (q : ZMod 8) := by rw [h33, one_mul]
      _ = 3 * (3 * (q : ZMod 8)) := by ring
      _ = 3 * (4 * (a : ZMod 8)) := hmul
      _ = (3 * 4) * (a : ZMod 8) := by ring
      _ = 4 * (a : ZMod 8) := by rw [h34]
  · have hq : q = a := by omega
    rw [hq]; simp
  · have hcast : ((5 * q : ℕ) : ZMod 8) = ((4 * a : ℕ) : ZMod 8) :=
      congrArg (Nat.cast (R := ZMod 8)) heq
    push_cast at hcast
    have hmul := congrArg (fun x : ZMod 8 => (5 : ZMod 8) * x) hcast
    have h55 : (5 : ZMod 8) * 5 = 1 := by decide
    have h54 : (5 : ZMod 8) * 4 = 4 := by decide
    calc
      (q : ZMod 8) = (5 * 5) * (q : ZMod 8) := by rw [h55, one_mul]
      _ = 5 * (5 * (q : ZMod 8)) := by ring
      _ = 5 * (4 * (a : ZMod 8)) := hmul
      _ = (5 * 4) * (a : ZMod 8) := by ring
      _ = 4 * (a : ZMod 8) := by rw [h54]
  · have h3q : 3 * q = 2 * a := by omega
    have hcast : ((3 * q : ℕ) : ZMod 8) = ((2 * a : ℕ) : ZMod 8) :=
      congrArg (Nat.cast (R := ZMod 8)) h3q
    push_cast at hcast
    have hmul := congrArg (fun x : ZMod 8 => (3 : ZMod 8) * x) hcast
    have h33 : (3 : ZMod 8) * 3 = 1 := by decide
    have h32 : (3 : ZMod 8) * 2 = 6 := by decide
    calc
      (q : ZMod 8) = (3 * 3) * (q : ZMod 8) := by rw [h33, one_mul]
      _ = 3 * (3 * (q : ZMod 8)) := by ring
      _ = 3 * (2 * (a : ZMod 8)) := hmul
      _ = (3 * 2) * (a : ZMod 8) := by ring
      _ = 6 * (a : ZMod 8) := by rw [h32]
  · have hcast : ((7 * q : ℕ) : ZMod 8) = ((4 * a : ℕ) : ZMod 8) :=
      congrArg (Nat.cast (R := ZMod 8)) heq
    push_cast at hcast
    have hmul := congrArg (fun x : ZMod 8 => (7 : ZMod 8) * x) hcast
    have h77 : (7 : ZMod 8) * 7 = 1 := by decide
    have h74 : (7 : ZMod 8) * 4 = 4 := by decide
    calc
      (q : ZMod 8) = (7 * 7) * (q : ZMod 8) := by rw [h77, one_mul]
      _ = 7 * (7 * (q : ZMod 8)) := by ring
      _ = 7 * (4 * (a : ZMod 8)) := hmul
      _ = (7 * 4) * (a : ZMod 8) := by ring
      _ = 4 * (a : ZMod 8) := by rw [h74]

/-- Reduction of `G n` modulo 8 for all `n ≥ 8`. -/
theorem G_map_zmod8 {n : ℕ} (hn : 8 ≤ n) :
    let e := Nat.log 2 n
    let m := 2 ^ (e - 2)
    let b := n / m
    let a := L n / 2 ^ e
    (G n).map (Int.castRingHom (ZMod 8)) = C (a : ZMod 8) * dyadicPolyMod8 m b := by
  intro e m b a
  have he3 : 3 ≤ e := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have hm_pos : 0 < m := Nat.one_le_two_pow
  have h4m : 4 * m = 2 ^ e := by
    dsimp [m]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (e - 2) = e by omega]
  have h8m : 8 * m = 2 ^ (e + 1) := by
    rw [show 8 * m = 2 * (4 * m) by omega, h4m, pow_succ']
  have hle_n : 4 * m ≤ n := by rw [h4m]; exact Nat.pow_log_le_self 2 (by omega)
  have hlt_n : n < 8 * m := by rw [h8m]; exact Nat.lt_pow_succ_log_self (by omega) n
  have hb4 : 4 ≤ b := (Nat.le_div_iff_mul_le hm_pos).mpr hle_n
  have hb7 : b ≤ 7 := by
    have : n / m < 8 := (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt_n
    omega
  have hL_eq : L n = 4 * m * a := by
    rw [h4m]
    exact (Nat.mul_div_cancel' (two_pow_log_dvd_L (by omega))).symm
  have h8_dvd_L : 8 ∣ L n := by
    have h23 : 2 ^ 3 ∣ 2 ^ e := Nat.pow_dvd_pow 2 he3
    exact dvd_trans (by norm_num : 8 ∣ 2 ^ 3) (dvd_trans h23 (two_pow_log_dvd_L (by omega)))
  have hL_zero : ((L n : ℤ) : ZMod 8) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact h8_dvd_L
  simp only [G, Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom, hL_zero, map_zero, zero_add]
  have hzero_not_dvd : ∀ k ∈ Finset.Icc 1 n, ¬ m ∣ k →
      (((L n / k : ℕ) : ℤ) : ZMod 8) = 0 := by
    intro k hk hndvd
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkn := (Finset.mem_Icc.mp hk).2
    have hk0 : k ≠ 0 := by omega
    have hkdvd : k ∣ L n := dvd_L hk1 hkn
    have hfk : k.factorization 2 < e - 2 := by
      by_contra hge
      push Not at hge
      apply hndvd
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk0).mpr hge
    have hdiv0 : L n / k ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hk0, Nat.le_of_dvd (L_pos n) hkdvd⟩
    have hfdiv : 3 ≤ (L n / k).factorization 2 := by
      rw [Nat.factorization_div hkdvd, Finsupp.tsub_apply, L_factorization_two (by omega)]
      omega
    have h8dvd : 8 ∣ L n / k := by
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hdiv0).mpr hfdiv
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact h8dvd
  have hsplit : ∑ k ∈ Finset.Icc 1 n, C (((L n / k : ℕ) : ℤ) : ZMod 8) * X ^ k =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => m ∣ k),
        C (((L n / k : ℕ) : ℤ) : ZMod 8) * X ^ k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => m ∣ k)]
    have h2 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ m ∣ k),
        C (((L n / k : ℕ) : ℤ) : ZMod 8) * X ^ k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [hzero_not_dvd k hk.1 hk.2, map_zero, zero_mul]
    rw [h2, add_zero]
  rw [hsplit]
  have himg : (Finset.Icc 1 n).filter (fun k => m ∣ k) =
      (Finset.Icc 1 b).image (fun j => j * m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, mul_comm j m⟩
      · by_contra hj0; push Not at hj0
        have : j = 0 := by omega
        subst this; simp at hk1
      · exact (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; exact hkn)
    · rintro ⟨j, ⟨hj1, hjb⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨j, mul_comm j m⟩⟩
      · exact le_trans (by omega : 1 ≤ 1 * m) (Nat.mul_le_mul_right m hj1)
      · exact le_trans (Nat.mul_le_mul_right m hjb) (Nat.div_mul_le_self n m)
  rw [himg, Finset.sum_image (fun j₁ _ j₂ _ h => Nat.eq_of_mul_eq_mul_right hm_pos h)]
  have hterm : ∀ j ∈ Finset.Icc 1 b,
      C (((L n / (j * m) : ℕ) : ℤ) : ZMod 8) * X ^ (j * m) =
      C (a : ZMod 8) * (C (dyadicCoeffMod8 j) * X ^ (j * m)) := by
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hjb := (Finset.mem_Icc.mp hj).2
    have hj7 : j ≤ 7 := le_trans hjb hb7
    have hjm_le : j * m ≤ n := le_trans (Nat.mul_le_mul_right m hjb) (Nat.div_mul_le_self n m)
    have hjm_pos : 1 ≤ j * m := le_trans (by omega : 1 ≤ 1 * m) (Nat.mul_le_mul_right m hj1)
    have hdvd_jm : j * m ∣ L n := dvd_L hjm_pos hjm_le
    have hmul_eq : j * (L n / (j * m)) = 4 * a := by
      have h1 : j * m * (L n / (j * m)) = L n := Nat.mul_div_cancel' hdvd_jm
      conv_rhs at h1 => rw [hL_eq]
      have h2 : (j * (L n / (j * m))) * m = (4 * a) * m := by linarith
      exact Nat.eq_of_mul_eq_mul_right hm_pos h2
    have hcoeff := zmod8_coeff_of_mul_eq hj1 hj7 hmul_eq
    rw [Int.cast_natCast, hcoeff, map_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  interval_cases b
  · have hset : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hset]; simp [dyadicPolyMod8, dyadicCoeffMod8]; ring
  · have hset : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [hset]; simp [dyadicPolyMod8, dyadicCoeffMod8]; ring
  · have hset : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [hset]; simp [dyadicPolyMod8, dyadicCoeffMod8]; ring
  · have hset : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hset]; simp [dyadicPolyMod8, dyadicCoeffMod8]; ring

end IntegerScaling

/-! ## Section 5: Mod-8 Dyadic Discriminant Theorem -/

section MainTheorem

/-- The residue of `P_n = Res(G_n, Q_n, n, n - 1)` modulo 8 as a function of the
leading two bits `b = ⌊n / 2^(⌊log₂ n⌋ - 2)⌋ ∈ {4, 5, 6, 7}`. -/
def dyadicResidueOfQuarter : ℕ → ZMod 8
  | 4 => 3
  | 5 => 7
  | 6 => 1
  | _ => 5

def dyadicResidueMod8 (n : ℕ) : ZMod 8 :=
  dyadicResidueOfQuarter (n / 2 ^ (Nat.log 2 n - 2))

lemma G_map_rat (n : ℕ) :
    (G n).map (Int.castRingHom ℚ) = C (L n : ℚ) * Yamamura.truncatedLog n := by
  simp only [G, Yamamura.truncatedLog, Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom,
    Int.cast_natCast, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkn := (Finset.mem_Icc.mp hk).2
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    have h1 := (Finset.mem_Icc.mp hk₁).1
    have h2 := (Finset.mem_Icc.mp hk₂).1
    omega
  · intro j hj
    have hjn := Finset.mem_range.mp hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkn := (Finset.mem_Icc.mp hk).2
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub, ← mul_assoc, ← map_mul]
    congr 2
    have hkdvd : k ∣ L n := dvd_L hk1 hkn
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_div hkdvd hk0]
    field_simp

lemma derivative_truncatedLog (n : ℕ) :
    (Yamamura.truncatedLog n).derivative = (Q n).map (Int.castRingHom ℚ) := by
  simp only [Yamamura.truncatedLog, Q, derivative_add, derivative_one, zero_add, derivative_sum,
    derivative_C_mul, derivative_X_pow, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]
  apply Finset.sum_congr rfl
  intro k _
  have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, ← map_mul]
  have h1 : (1 : ℚ) / (k + 1 : ℕ) * (k + 1 : ℕ) = 1 := by field_simp
  rw [h1, map_one, one_mul, Nat.add_sub_cancel]

lemma coeff_truncatedLog (n k : ℕ) :
    (Yamamura.truncatedLog n).coeff k =
      if k = 0 then 1 else if k ≤ n then (1 : ℚ) / (k : ℕ) else 0 := by
  simp only [Yamamura.truncatedLog, coeff_add, coeff_one]
  change (if k = 0 then (1 : ℚ) else 0) +
      Polynomial.lcoeff ℚ k (∑ x ∈ Finset.range n, C ((1 : ℚ) / (x + 1 : ℕ)) * X ^ (x + 1)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte]
    have h0 : ∑ x ∈ Finset.range n, (1 : ℚ) / (x + 1 : ℕ) * (if 0 = x + 1 then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp
    rw [h0, add_zero]
  · simp only [hk0, ↓reduceIte, zero_add]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]
      rw [Finset.sum_eq_single (k - 1)]
      · have hsub : k - 1 + 1 = k := by omega
        simp [hsub]
      · intro x _ hx
        have hne : k ≠ x + 1 := by omega
        simp [hne]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · simp only [hkn, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x hx
      have hxn := Finset.mem_range.mp hx
      have hne : k ≠ x + 1 := by omega
      simp [hne]

lemma natDegree_truncatedLog {n : ℕ} (hn : 1 ≤ n) :
    (Yamamura.truncatedLog n).natDegree = n := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_truncatedLog]
    have hk0 : k ≠ 0 := by omega
    have hkn : ¬ k ≤ n := by omega
    simp [hk0, hkn]
  · apply le_natDegree_of_ne_zero
    rw [coeff_truncatedLog]
    have hn0 : n ≠ 0 := by omega
    simp [hn0]

lemma leadingCoeff_truncatedLog {n : ℕ} (hn : 1 ≤ n) :
    (Yamamura.truncatedLog n).leadingCoeff = (1 : ℚ) / (n : ℕ) := by
  rw [Polynomial.leadingCoeff, natDegree_truncatedLog hn, coeff_truncatedLog]
  have hn0 : n ≠ 0 := by omega
  simp [hn0]

lemma natDegree_G {n : ℕ} (hn : 1 ≤ n) : (G n).natDegree = n := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj, G_map_rat]
  have hL0 : (L n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (L_pos n).ne'
  rw [Polynomial.natDegree_C_mul hL0, natDegree_truncatedLog hn]

lemma natDegree_Q {n : ℕ} (hn : 1 ≤ n) : (Q n).natDegree = n - 1 := by
  have hcoeff : ∀ k : ℕ, (Q n).coeff k = if k < n then 1 else 0 := by
    intro k
    change Polynomial.lcoeff ℤ k (∑ x ∈ Finset.range n, X ^ x) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_X_pow]
    by_cases hk : k < n
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    · simp only [hk, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hne : k ≠ j := by omega
      simp [hne]
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hcoeff]
    have : ¬ k < n := by omega
    simp [this]
  · apply le_natDegree_of_ne_zero
    rw [hcoeff]
    have : n - 1 < n := by omega
    simp [this]

lemma X_sub_one_mul_Q (n : ℕ) : (X - 1 : ℤ[X]) * Q n = X ^ n - 1 := by
  rw [mul_comm, Q]
  exact geom_sum_mul (X : ℤ[X]) n

lemma resultant_X_pow_sub_one_G {n : ℕ} (hn : 1 ≤ n) :
    resultant (X ^ n - 1) (G n) n n = (G n).eval 1 * resultant (G n) (Q n) n (n - 1) := by
  have hdegG : (G n).natDegree ≤ n := le_of_eq (natDegree_G hn)
  have hdegQ : (Q n).natDegree = n - 1 := natDegree_Q hn
  have hdegX1 : (X - 1 : ℤ[X]).natDegree = 1 := natDegree_X_sub_C (1 : ℤ)
  have hsum_deg : (X - 1 : ℤ[X]).natDegree + (Q n).natDegree = n := by omega
  have hmul := resultant_mul_left (X - 1 : ℤ[X]) (Q n) (G n) n hdegG
  rw [X_sub_one_mul_Q, hsum_deg, hdegX1, hdegQ] at hmul
  rw [hmul]
  have hX1 : resultant (X - 1 : ℤ[X]) (G n) 1 n = (G n).eval 1 := by
    have := resultant_X_sub_C_pow_left (1 : ℤ) (G n) 1 n hdegG
    rw [pow_one, map_one, pow_one] at this
    exact this
  have hcomm : resultant (Q n) (G n) (n - 1) n = resultant (G n) (Q n) n (n - 1) := by
    rw [resultant_comm]
    have heven : Even ((n - 1) * n) := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨(n - 1) * k, by rw [hk]; ring⟩
      · exact ⟨k * n, by rw [show n - 1 = 2 * k by omega]; ring⟩
    rw [heven.neg_one_pow, one_mul]
  rw [hX1, hcomm]

/-- Main mod-8 congruence: for every odd `n ≥ 9`,
`P_n = Res(G_n, Q_n, n, n - 1) ≡ r_b (mod 8)` where `(r_4, r_5, r_6, r_7) = (3, 7, 1, 5)`. -/
theorem res_G_Q_mod_eight {n : ℕ} (hn : 9 ≤ n) (hodd : n % 2 = 1) :
    ((resultant (G n) (Q n) n (n - 1) : ℤ) : ZMod 8) = dyadicResidueMod8 n := by
  set e := Nat.log 2 n
  set m := 2 ^ (e - 2)
  set b := n / m
  set a := L n / 2 ^ e
  have he3 : 3 ≤ e := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have hm_pos : 0 < m := Nat.one_le_two_pow
  have h4m : 4 * m = 2 ^ e := by
    dsimp [m]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (e - 2) = e by omega]
  have h8m : 8 * m = 2 ^ (e + 1) := by rw [show 8 * m = 2 * (4 * m) by omega, h4m, pow_succ']
  have hle_n : 4 * m ≤ n := by rw [h4m]; exact Nat.pow_log_le_self 2 (by omega)
  have hlt_n : n < 8 * m := by rw [h8m]; exact Nat.lt_pow_succ_log_self (by omega) n
  have hb4 : 4 ≤ b := (Nat.le_div_iff_mul_le hm_pos).mpr hle_n
  have hb7 : b ≤ 7 := by
    have : n / m < 8 := (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt_n
    omega
  have hbm : b * m ≤ n := Nat.div_mul_le_self n m
  have hcop : Nat.Coprime m n := by
    apply Nat.Coprime.pow_left
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have ha_odd : a % 2 = 1 := L_div_two_pow_odd (by omega)
  have ha_sq : (a : ZMod 8) * (a : ZMod 8) = 1 := by
    have hdecomp : a = 2 * (a / 2) + 1 := by omega
    have hmod8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    have hcast : (a : ZMod 8) = ((a % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod a 8).symm
    rw [hcast]
    rcases hmod8 with h | h | h | h <;> rw [h] <;> decide
  have ha_pow : (a : ZMod 8) ^ n = (a : ZMod 8) := by
    have hdecomp : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hdecomp]
    rw [pow_succ, pow_mul, show (a : ZMod 8) ^ 2 = 1 by simpa [sq] using ha_sq, one_pow, one_mul]
  let φ : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  have hG8 : (G n).map φ = C (a : ZMod 8) * dyadicPolyMod8 m b := G_map_zmod8 (by omega)
  have hres_eq := congrArg φ (resultant_X_pow_sub_one_G (n := n) (by omega))
  rw [map_mul, ← resultant_map_map] at hres_eq
  have hXmap : (X ^ n - 1 : ℤ[X]).map φ = (X ^ n - 1 : (ZMod 8)[X]) := by simp
  rw [hXmap, hG8, resultant_C_mul_right, ha_pow,
    resultant_X_pow_sub_one_eq_det_circulant (by omega),
    det_circulantMat_dyadicPolyMod8 hn hodd hcop hb4 hb7 hbm] at hres_eq
  have heval1 : φ ((G n).eval 1) = (a : ZMod 8) * (dyadicPolyMod8 m b).eval 1 := by
    have := Polynomial.eval_map_apply φ (p := G n) (x := 1)
    simp only [map_one] at this
    rw [← this, hG8, eval_mul, eval_C]
  rw [heval1] at hres_eq
  have hcancel_a :
      (if b ≤ 5 then (1 : ZMod 8) else 5) =
      (dyadicPolyMod8 m b).eval 1 * φ (resultant (G n) (Q n) n (n - 1)) := by
    have hmul := congrArg (fun x : ZMod 8 => (a : ZMod 8) * x) hres_eq
    calc
      (if b ≤ 5 then (1 : ZMod 8) else 5)
        = ((a : ZMod 8) * (a : ZMod 8)) * (if b ≤ 5 then (1 : ZMod 8) else 5) := by
            rw [ha_sq, one_mul]
      _ = (a : ZMod 8) * ((a : ZMod 8) * (if b ≤ 5 then (1 : ZMod 8) else 5)) := by ring
      _ = (a : ZMod 8) * ((a : ZMod 8) * (dyadicPolyMod8 m b).eval 1 *
            φ (resultant (G n) (Q n) n (n - 1))) := hmul
      _ = ((a : ZMod 8) * (a : ZMod 8)) * ((dyadicPolyMod8 m b).eval 1 *
            φ (resultant (G n) (Q n) n (n - 1))) := by ring
      _ = (dyadicPolyMod8 m b).eval 1 * φ (resultant (G n) (Q n) n (n - 1)) := by
            rw [ha_sq, one_mul]
  rw [eval_one_dyadicPolyMod8 m b hb4 hb7] at hcancel_a
  change φ (resultant (G n) (Q n) n (n - 1)) = dyadicResidueOfQuarter b
  interval_cases b <;> dsimp [dyadicResidueOfQuarter]
  · simp only [show 4 ≤ 5 by omega, ↓reduceIte] at hcancel_a
    have hmul := congrArg (fun x : ZMod 8 => (3 : ZMod 8) * x) hcancel_a
    have h33 : (3 : ZMod 8) * 3 = 1 := by decide
    calc
      φ (resultant (G n) (Q n) n (n - 1))
        = (3 * 3) * φ (resultant (G n) (Q n) n (n - 1)) := by rw [h33, one_mul]
      _ = 3 * (3 * φ (resultant (G n) (Q n) n (n - 1))) := by ring
      _ = 3 * 1 := hmul.symm
      _ = 3 := by decide
  · simp only [le_refl, ↓reduceIte] at hcancel_a
    have hmul := congrArg (fun x : ZMod 8 => (7 : ZMod 8) * x) hcancel_a
    have h77 : (7 : ZMod 8) * 7 = 1 := by decide
    calc
      φ (resultant (G n) (Q n) n (n - 1))
        = (7 * 7) * φ (resultant (G n) (Q n) n (n - 1)) := by rw [h77, one_mul]
      _ = 7 * (7 * φ (resultant (G n) (Q n) n (n - 1))) := by ring
      _ = 7 * 1 := hmul.symm
      _ = 7 := by decide
  · simp only [show ¬ (6 ≤ 5) by omega, ↓reduceIte] at hcancel_a
    have hmul := congrArg (fun x : ZMod 8 => (5 : ZMod 8) * x) hcancel_a
    have h55 : (5 : ZMod 8) * 5 = 1 := by decide
    calc
      φ (resultant (G n) (Q n) n (n - 1))
        = (5 * 5) * φ (resultant (G n) (Q n) n (n - 1)) := by rw [h55, one_mul]
      _ = 5 * (5 * φ (resultant (G n) (Q n) n (n - 1))) := by ring
      _ = 5 * 5 := hmul.symm
      _ = 1 := by decide
  · simp only [show ¬ (7 ≤ 5) by omega, ↓reduceIte] at hcancel_a
    simpa using hcancel_a.symm

private lemma isSquare_int_of_isSquare_rat {z : ℤ} (h : IsSquare (z : ℚ)) : IsSquare z := by
  rcases h with ⟨q, hq⟩
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have hmul : (z : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
    calc
      (z : ℚ) * (q.den : ℚ) ^ 2 = q * q * (q.den : ℚ) ^ 2 := by rw [hq]
      _ = ((q.num : ℚ) / (q.den : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) ^ 2 := by
            rw [hq_eq]
      _ = (q.num : ℚ) ^ 2 := by field_simp
  have hz_int : z * (q.den : ℤ) ^ 2 = q.num ^ 2 := by exact_mod_cast hmul
  have hdvd_sq : (q.den : ℤ) ^ 2 ∣ q.num ^ 2 := ⟨z, by linarith⟩
  have hdvd_nat : q.den ^ 2 ∣ q.num.natAbs ^ 2 := by
    rw [← Int.natAbs_dvd_natAbs] at hdvd_sq
    simpa [Int.natAbs_pow] using hdvd_sq
  have hdvd : q.den ∣ q.num.natAbs := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp hdvd_nat
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.symm.dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hden1] at hz_int
  simp only [Nat.cast_one, mul_one, sq] at hz_int
  exact ⟨q.num, hz_int⟩

/-- Non-squareness of `(truncatedLog n).discr` whenever `n ≥ 9`, `n ≡ 1 (mod 4)`, and
`n * dyadicResidueMod8 n ≠ 1` in `ZMod 8` (covering 75% of all `n ≡ 1 (mod 4)`). -/
theorem not_isSquare_discr_of_dyadic_mod_eight {n : ℕ} (hn : 9 ≤ n) (hmod4 : n % 4 = 1)
    (hne : (n : ZMod 8) * dyadicResidueMod8 n ≠ 1) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  intro hsq
  have hodd : n % 2 = 1 := by omega
  have hdegF : (Yamamura.truncatedLog n).natDegree = n := natDegree_truncatedLog (by omega)
  have hdegPos : 0 < (Yamamura.truncatedLog n).degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hdegF; omega), hdegF]
    exact_mod_cast (by omega : 0 < n)
  have hres_deriv := Polynomial.resultant_deriv hdegPos
  rw [hdegF, derivative_truncatedLog, leadingCoeff_truncatedLog (by omega)] at hres_deriv
  let ψ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hres_G : ((resultant (G n) (Q n) n (n - 1) : ℤ) : ℚ) =
      (L n : ℚ) ^ (n - 1) * resultant (Yamamura.truncatedLog n) ((Q n).map ψ) n (n - 1) := by
    have hmap := resultant_map_map (f := G n) (g := Q n) (m := n) (n := n - 1) ψ
    rw [G_map_rat, resultant_C_mul_left] at hmap
    simpa [ψ] using hmap.symm
  have hsign : ((-1 : ℚ) ^ (n * (n - 1) / 2)) = 1 := by
    have heven : Even (n * (n - 1) / 2) := by
      have hk : n - 1 = 4 * ((n - 1) / 4) := by omega
      refine ⟨n * ((n - 1) / 4), ?_⟩
      have : n * (n - 1) = 2 * (2 * (n * ((n - 1) / 4))) := by
        calc
          n * (n - 1) = n * (4 * ((n - 1) / 4)) := by conv_lhs => rw [hk]
          _ = 2 * (2 * (n * ((n - 1) / 4))) := by ring
      omega
    exact heven.neg_one_pow
  have hrel : (((n : ℤ) * resultant (G n) (Q n) n (n - 1) : ℤ) : ℚ) =
      ((L n : ℚ) ^ ((n - 1) / 2)) ^ 2 * (Yamamura.truncatedLog n).discr := by
    rw [Int.cast_mul, Int.cast_natCast, hres_G, hres_deriv, hsign, one_mul]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (L n : ℚ) ^ (n - 1) = ((L n : ℚ) ^ ((n - 1) / 2)) ^ 2 := by
      rw [← pow_mul, show (n - 1) / 2 * 2 = n - 1 by omega]
    rw [hpow]
    field_simp
  have hsq_int : IsSquare ((n : ℤ) * resultant (G n) (Q n) n (n - 1)) := by
    apply isSquare_int_of_isSquare_rat
    rw [hrel]
    rcases hsq with ⟨r, hr⟩
    exact ⟨(L n : ℚ) ^ ((n - 1) / 2) * r, by rw [hr]; ring⟩
  rcases hsq_int with ⟨w, hw⟩
  have hmod8 := congrArg (Int.cast (R := ZMod 8)) hw
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, res_G_Q_mod_eight hn hodd] at hmod8
  have hodd_prod : ∀ x : ZMod 8, x * x = 0 ∨ x * x = 1 ∨ x * x = 4 := by decide
  have hval : (n : ZMod 8) * dyadicResidueMod8 n = 0 ∨
      (n : ZMod 8) * dyadicResidueMod8 n = 1 ∨
      (n : ZMod 8) * dyadicResidueMod8 n = 4 := by
    rw [hmod8]; exact hodd_prod (w : ZMod 8)
  have hres_odd : dyadicResidueMod8 n = 3 ∨ dyadicResidueMod8 n = 7 ∨
      dyadicResidueMod8 n = 1 ∨ dyadicResidueMod8 n = 5 := by
    dsimp [dyadicResidueMod8, dyadicResidueOfQuarter]
    split <;> simp
  have hn_mod8 : (n : ZMod 8) = 1 ∨ (n : ZMod 8) = 5 := by
    have hmod : n % 8 = 1 ∨ n % 8 = 5 := by omega
    rw [← ZMod.natCast_mod n 8]
    rcases hmod with h | h <;> rw [h] <;> simp
  rcases hn_mod8 with hnn | hnn <;> rcases hres_odd with hr | hr | hr | hr <;>
    (rw [hnn, hr] at hne hval; revert hne hval; decide)

/-- Corollary for odd squares: for every odd `s ≥ 3` whose square `n = s^2` does not fall in the
third dyadic quarter `[3/2 * 2^e, 7/4 * 2^e)` (i.e. `b = ⌊s^2 / 2^(e - 2)⌋ ≠ 6`),
`(truncatedLog (s ^ 2)).discr` is not a rational square. -/
theorem not_isSquare_discr_of_odd_square_three_quarters {s : ℕ} (hs : 3 ≤ s) (hodd : s % 2 = 1)
    (hb : s ^ 2 / 2 ^ (Nat.log 2 (s ^ 2) - 2) ≠ 6) :
    ¬ IsSquare (Yamamura.truncatedLog (s ^ 2)).discr := by
  have hn9 : 9 ≤ s ^ 2 := by nlinarith
  have hs_mod8 : s ^ 2 % 8 = 1 := by
    have hdecomp : s = 2 * (s / 2) + 1 := by omega
    have hsq : s ^ 2 = 4 * (s / 2) * (s / 2 + 1) + 1 := by nlinarith
    have heven : 2 ∣ (s / 2) * (s / 2 + 1) := Nat.even_mul_succ_self (s / 2) |>.two_dvd
    rcases heven with ⟨k, hk⟩
    have : s ^ 2 = 8 * k + 1 := by linarith
    omega
  have hmod4 : s ^ 2 % 4 = 1 := by omega
  have hcast1 : ((s ^ 2 : ℕ) : ZMod 8) = 1 := by
    rw [← ZMod.natCast_mod (s ^ 2) 8, hs_mod8]; decide
  apply not_isSquare_discr_of_dyadic_mod_eight hn9 hmod4
  rw [hcast1, one_mul]
  dsimp [dyadicResidueMod8, dyadicResidueOfQuarter]
  split
  · decide
  · decide
  · rename_i h; exact (hb h).elim
  · decide

end MainTheorem

end Yamamura.Research.DyadicDiscriminantMod8
