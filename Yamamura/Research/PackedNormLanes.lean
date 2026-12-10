import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Fin

namespace Yamamura.Research.PackedNormLanes

open Polynomial

/-- After packing a list of bounded natural numbers, division and remainder
recover the lane, including zero lanes beyond the stored support. -/
theorem extractLane (b : ℕ) (hb : 0 < b) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < b) (i : ℕ) :
    Nat.ofDigits b ds / b ^ i % b = ds.getD i 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i hb ds hd, Nat.ofDigits_mod_eq_head!]
  have H : (ds.drop i).head! = ds.getD i 0 := by
    simp [List.head!_eq_head?_getD]
  rw [← H]
  have ht : ∀ x ∈ ds.drop i, x < b := fun x hx => hd x (List.mem_of_mem_drop hx)
  cases he : ds.drop i with
  | nil => simp
  | cons x xs =>
    have hx : x < b := ht x (he.symm ▸ List.mem_cons_self)
    simpa using Nat.mod_eq_of_lt hx

private theorem sum_ofFn_nat {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

theorem eval_asLanes (p : ℕ[X]) {n : ℕ} (hp : p.natDegree < n) (b : ℕ) :
    Nat.ofDigits b (List.ofFn fun k : Fin n => p.coeff k) = p.eval b := by
  rw [Nat.ofDigits_eq_sum_mapIdx]
  have h : (List.ofFn (fun k : Fin n => p.coeff k)).mapIdx (fun i a => a * b ^ i) =
      List.ofFn (fun k : Fin n => p.coeff k * b ^ (k : ℕ)) := by
    apply List.ext_getElem
    · simp
    · intros
      simp
  rw [h, sum_ofFn_nat, Polynomial.eval_eq_sum_range' hp]
  exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i * b ^ i) n

/-- If the convolution coefficients all fit a single lane, a single
integer product and extraction compute any desired coefficient. -/
theorem coeff_mul_extract (p q : ℕ[X]) {n b : ℕ} (hb : 0 < b)
    (hn : (p*q).natDegree < n) (hsmall : ∀ i < n, (p*q).coeff i < b)
    (i : ℕ) (hi : i < n) :
    (p.eval b * q.eval b) / b ^ i % b = (p*q).coeff i := by
  rw [← Polynomial.eval_mul, ← eval_asLanes (p*q) hn]
  rw [extractLane b hb _ (by
    intro d hd
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
    exact hsmall k k.isLt)]
  simp [List.getD_eq_getElem?_getD, hi]


/-- A convolution lane sums at most L terms when the first factor has
L slots. The other block can be shorter and need not have leading zeros removed. -/
theorem convolution_le (p q : ℕ[X]) {L A B : ℕ}
    (hp : p.natDegree < L) (hA : ∀ i, p.coeff i ≤ A) (hB : ∀ i, q.coeff i ≤ B)
    (k : ℕ) : (p*q).coeff k ≤ L * (A*B) := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  let m := min L (k+1)
  have hm : m ≤ k+1 := Nat.min_le_right _ _
  have he : (∑ i ∈ Finset.range m, p.coeff i * q.coeff (k-i)) =
      ∑ i ∈ Finset.range (k+1), p.coeff i * q.coeff (k-i) := by
    apply Finset.sum_subset (Finset.range_mono hm)
    intro i hi hnot
    have hiK : i < k+1 := Finset.mem_range.mp hi
    have hLi : L ≤ i := by
      by_contra! hh
      exact hnot (Finset.mem_range.mpr (lt_min hh hiK))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_le hLi), zero_mul]
  rw [← he]
  calc
    _ ≤ ∑ _i ∈ Finset.range m, A*B := Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hA i) (hB (k-i))
    _ = m * (A*B) := by simp
    _ ≤ L * (A*B) := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)

theorem safeCoeffMul (p q : ℕ[X]) {L A B b : ℕ} (hp : p.natDegree < L)
    (hA : ∀ i, p.coeff i ≤ A) (hB : ∀ i, q.coeff i ≤ B)
    (hb : L * (A*B) < b) {k : ℕ} (hk : k ≤ (p*q).natDegree) :
    (p.eval b * q.eval b) / b^k % b = (p*q).coeff k :=
  coeff_mul_extract p q (Nat.zero_lt_of_lt hb) (Nat.lt_succ_self _)
    (fun i _ => (convolution_le p q hp hA hB i).trans_lt hb) k (Nat.lt_succ_of_le hk)

end Yamamura.Research.PackedNormLanes
