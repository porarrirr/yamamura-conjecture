module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A bound on full fibres of roots of a truncated logarithm

The Frobenius and norm arguments supplying the fibre for an odd valuation
are separate. The bound below works over any field with the indicated
denominators nonzero.
-/

public section
namespace Yamamura.Research.TernarySupport

open Polynomial Finset
variable {K : Type*} [Field K]

/-- Clear a whole row of the Cauchy matrix. At zero only the term of
index zero survives, so the polynomial cannot have l distinct roots. -/
private theorem cauchy_rows {l : ℕ} (hl : 0 < l) (y : K) (shift : ℕ → K)
    (hz : shift 0 = 0) (hn : ∀ j ∈ range l, j ≠ 0 → shift j ≠ 0)
    (S : Finset ℕ) (u : ℕ → K) (hu : Set.InjOn u S)
    (hden : ∀ i ∈ S, ∀ j ∈ range l, u i + shift j ≠ 0)
    (hrow : ∀ i ∈ S, ∑ j ∈ range l, y ^ j / (u i + shift j) = 0) :
    S.card < l := by
  classical
  let P : K[X] := ∑ j ∈ range l,
    C (y ^ j) * ∏ k ∈ (range l).erase j, (X + C (shift k))
  have hd : P.natDegree ≤ l - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_prod_le _ _).trans
    simp [card_erase_of_mem hj]
  have hev (x : K) : P.eval x =
      ∑ j ∈ range l, y ^ j * ∏ k ∈ (range l).erase j, (x + shift k) := by
    simp only [P, eval_finsetSum, eval_mul, eval_prod, eval_C, eval_add, eval_X]
  have h0 : P.eval 0 ≠ 0 := by
    have hm : 0 ∈ range l := mem_range.mpr hl
    rw [hev, sum_eq_single_of_mem 0 hm, pow_zero, one_mul]
    · refine prod_ne_zero_iff.mpr fun k hk ↦ ?_
      rw [zero_add]
      exact hn k (mem_erase.mp hk).2 (mem_erase.mp hk).1
    · intro j _ hj
      rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj, hm⟩) (by rw [hz, zero_add]), mul_zero]
  have hr (i : S) : P.eval (u i) = 0 := by
    rw [hev]
    let v k := u i + shift k
    calc
      _ = (∑ j ∈ range l, y ^ j / v j) * ∏ k ∈ range l, v k := by
        rw [sum_mul]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [← mul_prod_erase _ v hj, ← mul_assoc, div_mul_cancel₀ _ (hden i i.prop j hj)]
      _ = 0 := by rw [show (∑ j ∈ range l, y ^ j / v j) = 0 from hrow i i.prop, zero_mul]
  by_contra! he
  have hP := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := fun i : S ↦ u i) (fun i j hij ↦ Subtype.ext (hu i.prop j.prop hij)) hr
    (by rw [Fintype.card_coe]; omega)
  exact h0 (by rw [hP, eval_zero])

private theorem blocks (f : ℕ → K) (a w : ℕ) :
    ∑ i ∈ range (a*w), f i = ∑ i ∈ range w, ∑ j ∈ range a, f (j*w+i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [sum_range_succ (f := fun j ↦ f (j*w+_)), sum_add_distrib]

private theorem by_residue (f : ℕ → K) {w c : ℕ} (hc : c < w) (a : ℕ) :
    ∑ i ∈ range (a*w+c), f i =
      ∑ i ∈ range w, ∑ j ∈ range (if i < c then a+1 else a), f (j*w+i) := by
  rw [sum_range_add, blocks, ← sum_range_add_sum_Ico
    (fun i ↦ ∑ j ∈ range (if i < c then a+1 else a), f (j*w+i)) hc.le,
    ← sum_range_add_sum_Ico (fun i ↦ ∑ j ∈ range a, f (j*w+i)) hc.le,
    add_right_comm]
  congr 1
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi ↦ by rw [ite_eq_left (mem_range.mp hi), sum_range_succ]
  · exact sum_congr rfl fun i hi ↦ by rw [ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)]

private theorem residue_zero {a w c : ℕ} {y : K} {Z : Finset K}
    (hc : c < w) (hZ : Z.card = w) (hy : ∀ z ∈ Z, z ^ w = y)
    (hvan : ∀ z ∈ Z, ∑ i ∈ range (a*w+c), z ^ i / ((i : K)+1) = 0)
    {i : ℕ} (hi : i < w) :
    ∑ j ∈ range (if i < c then a+1 else a),
      y ^ j / ((i : K) + 1 + ↑(j*w)) = 0 := by
  let b (i : ℕ) := ∑ j ∈ range (if i < c then a+1 else a),
    y ^ j / ((i : K) + 1 + ↑(j*w))
  let P : K[X] := ∑ i ∈ range w, monomial i (b i)
  have hd : P.natDegree ≤ w - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ (natDegree_monomial_le _).trans ?_
    have := mem_range.mp hj
    omega
  have hP : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P Z ?_ (by omega)
    intro z hz
    rw [← hvan z hz, by_residue _ hc a]
    unfold P
    rw [eval_finsetSum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [eval_monomial]
    unfold b
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, mul_comm j w, pow_mul, hy z hz, Nat.cast_add]
    ring
  have h := congrArg (fun Q : K[X] ↦ Q.coeff i) hP
  simpa only [P, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, sum_ite_eq',
    ite_eq_left (mem_range.mpr hi), coeff_zero] using h

private theorem count_rows {a w c : ℕ} {y : K} {Z : Finset K}
    (hc : c < w) (hZ : Z.card = w) (hy : ∀ z ∈ Z, z ^ w = y)
    (hvan : ∀ z ∈ Z, ∑ i ∈ range (a*w+c), z ^ i / ((i : K)+1) = 0)
    (hnz : ∀ i : ℕ, 0 < i → i ≤ a*w+c → (i : K) ≠ 0)
    (S : Finset ℕ) (l : ℕ) (hl : 0 < l)
    (hs : ∀ i ∈ S, i < w ∧ (if i < c then a+1 else a) = l) :
    S.card < l := by
  rcases S.eq_empty_or_nonempty with he | ⟨i₀, hi₀⟩
  · simpa [he] using hl
  have hlt (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ range l) : j*w+i < a*w+c := by
    obtain ⟨hiw, he⟩ := hs i hi
    have hjl := mem_range.mp hj
    by_cases hja : j < a
    · have h := Nat.mul_le_mul_right w (show j+1 ≤ a by omega)
      rw [Nat.succ_mul] at h
      omega
    · split at he
      · rw [show j = a by omega]
        omega
      · omega
  have hi_lt (i : ℕ) (hi : i ∈ S) : i < a*w+c := by
    simpa using hlt i hi 0 (mem_range.mpr hl)
  let u (i : ℕ) := (i : K) + 1
  have hne (i j : ℕ) (hij : i < j) (hj : j ∈ S) : u i ≠ u j := by
    intro he
    have h := hi_lt j hj
    exact hnz (j-i) (by omega) (by omega) (by rw [Nat.cast_sub hij.le,
      sub_eq_zero.mpr (add_right_cancel he).symm])
  have hu : Set.InjOn u S := by
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun h ↦ hne j i h hi he.symm)
      (le_of_not_gt fun h ↦ hne i j h hj he)
  refine cauchy_rows hl y (fun j ↦ ↑(j*w)) (by simp) ?_ S u hu ?_ ?_
  · intro j hj h0
    have := hlt i₀ hi₀ j hj
    exact hnz _ (Nat.mul_pos (by omega) (by omega)) (by omega)
  · intro i hi j hj
    have := hlt i hi j hj
    have h := hnz (i+1+j*w) (by omega) (by omega)
    simpa only [Nat.cast_add, Nat.cast_one, u] using h
  · intro i hi
    obtain ⟨hiw, he⟩ := hs i hi
    rw [← he]
    exact residue_zero hc hZ hy hvan hiw

private theorem fibre_lt {k : ℕ} {Z : Finset K} (hk : 0 < k)
    (hvan : ∀ z ∈ Z, ∑ i ∈ range k, z ^ i / ((i : K)+1) = 0) :
    Z.card < k := by
  classical
  let P : K[X] := ∑ i ∈ range k, monomial i (((i : K)+1)⁻¹)
  have hd : P.natDegree ≤ k - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ (natDegree_monomial_le _).trans ?_
    have := mem_range.mp hj
    omega
  have hz (z : K) (h : z ∈ Z) : P.eval z = 0 := by
    rw [← hvan z h]
    unfold P
    rw [eval_finsetSum]
    exact sum_congr rfl fun i _ ↦ by rw [eval_monomial, div_eq_mul_inv, mul_comm]
  by_contra! he
  have hP := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P Z hz (by omega)
  have h := congrArg (fun Q : K[X] ↦ Q.coeff 0) hP
  simp [P, coeff_monomial, Finsupp.single_apply, hk] at h

/-- A full w-element fibre of the w-th power map in the zero set of
H_k(X)/X forces a quadratic restriction on w. -/
theorem fibre_bound {w k : ℕ} {y : K} {Z : Finset K}
    (hw : 0 < w) (hk : 0 < k) (hZ : Z.card = w) (hy : ∀ z ∈ Z, z ^ w = y)
    (hvan : ∀ z ∈ Z, ∑ i ∈ range k, z ^ i / ((i : K)+1) = 0)
    (hnz : ∀ i : ℕ, 0 < i → i ≤ k → (i : K) ≠ 0) :
    w < k ∧ w ^ 2 + w ≤ 2*k := by
  have hl : w < k := hZ ▸ fibre_lt hk hvan
  refine ⟨hl, ?_⟩
  let a := k / w
  let c := k % w
  have hc : c < w := Nat.mod_lt k hw
  have ha : 0 < a := Nat.div_pos hl.le hw
  have he : a*w+c = k := Nat.div_add_mod' k w
  rw [← he] at hvan hnz ⊢
  have top := count_rows hc hZ hy hvan hnz (range c) (a+1) (by omega)
    (fun i hi ↦ ⟨(mem_range.mp hi).trans hc, ite_eq_left (mem_range.mp hi)⟩)
  have bot := count_rows hc hZ hy hvan hnz (Ico c w) a ha
    (fun i hi ↦ ⟨(mem_Ico.mp hi).2, ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1)⟩)
  rw [card_range] at top
  rw [Nat.card_Ico] at bot
  have h := Nat.mul_le_mul_right w (show w+1 ≤ 2*a by omega)
  rw [pow_two]
  rw [Nat.succ_mul, mul_assoc] at h
  omega

/-- For p = 1 + λ f, n = u f and d ≥ n/B the contact has
d ≤ f w. This bounds both parameters independently of n. -/
theorem parameter_bound {w k p n f u a B : ℕ} {y : K} {Z : Finset K}
    (hw : 0 < w) (hk : 0 < k) (hZ : Z.card = w) (hy : ∀ z ∈ Z, z ^ w = y)
    (hvan : ∀ z ∈ Z, ∑ i ∈ range k, z ^ i / ((i : K)+1) = 0)
    (hnz : ∀ i : ℕ, 0 < i → i ≤ k → (i : K) ≠ 0)
    (hp : p = 1 + a * f) (hn : n = u * f) (hkp : k * p ≤ n) (hub : u ≤ B*w) :
    2*a < u ∧ a * (u+B) < 2 * B ^ 2 ∧ (2 ≤ a → 3 < B) := by
  obtain ⟨hwk, hquad⟩ := fibre_bound hw hk hZ hy hvan hnz
  have hlt : a * f < p := by omega
  have h1 : k*a < u := by
    apply Nat.lt_of_mul_lt_mul_right (a := f)
    rw [← hn, mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left hlt hk).trans_le hkp
  have hu : 0 < u := lt_of_le_of_lt (Nat.zero_le _) h1
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_right a (show 2 ≤ k by omega)) h1, ?_, ?_⟩
  · have h2 : (w^2+w)*a < 2*u := by
      calc
        _ ≤ 2*k*a := Nat.mul_le_mul_right a hquad
        _ < 2*u := by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h1 (by decide)
    apply Nat.lt_of_mul_lt_mul_right (a := u)
    calc
      _ = (u^2+B*u)*a := by ring
      _ ≤ ((B*w)^2+B*(B*w))*a := Nat.mul_le_mul_right a
        (Nat.add_le_add (Nat.pow_le_pow_left hub 2) (Nat.mul_le_mul_left B hub))
      _ = B^2*((w^2+w)*a) := by ring
      _ < B^2*(2*u) := Nat.mul_lt_mul_of_pos_left h2
        (pow_pos (Nat.pos_of_mul_pos_right (hu.trans_le hub)) _)
      _ = 2*B^2*u := by ring
  · intro ha
    by_contra! hB
    have h3 := (Nat.mul_le_mul_left k ha).trans_lt
      (h1.trans_le (hub.trans (Nat.mul_le_mul_right w hB)))
    have h4 : w < 2 := by nlinarith
    omega

end Yamamura.Research.TernarySupport
