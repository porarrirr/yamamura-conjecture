import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Yamamura.Research.MixedSquareAtomRank

/-- Once the leading odd dyadic numerator is cleared, the contributions
    of lower-denominator terms cannot cancel it. -/
theorem odd_numerator_preserved (lead tail : ℤ)
    (hl : lead % 2 = 1) (ht : tail % 2 = 0) :
    (lead+tail)%2=1 := by omega

theorem dyadic_separation (j a D : ℤ) (hd : D%2=0) (ha : a%2=1) :
    a-j*D ≤ -1 ∨ 1 ≤ a-j*D := by
  have hd' : (j*D)%2=0 := by rw [Int.mul_emod, hd, mul_zero, Int.zero_emod]
  omega

/-- Arithmetic step in r−φ(r) ≥ q+u−1 for r=q*u with u>1. -/
theorem radical_deficit (q u v : ℤ) (hq : 1 ≤ q) (hu : v+1 ≤ u) :
    u+q-1 ≤ q*u-(q-1)*v := by
  nlinarith [mul_nonneg (show 0 ≤ q-1 by linarith) (show 0 ≤ u-v-1 by linarith)]

/-- A nonprimitive prime would require the complementary conductor to
    divide q−1; the balanced range makes this impossible. -/
theorem balanced_no_exception {q d : ℕ} (hq : 1 < q) (hd : q ≤ d) :
    ¬ d ∣ q-1 := by
  intro h
  have hle := Nat.le_of_dvd (by omega : 0 < q-1) h
  omega

open scoped BigOperators

/-- An odd primitive exponent in the largest chosen index cannot be
    supplied by any smaller atom. Abstract parity argument. -/
theorem triangular_rank (S : Finset ℕ) (hs : S.Nonempty)
    (v : ℕ → ℕ → ZMod 2)
    (h : ∀ d ∈ S, ∃ p, v p d=1 ∧ ∀ i ∈ S, i<d → v p i=0) :
    ∃ p, ∑ i ∈ S, v p i=1 := by
  let d := S.max' hs
  have hd : d ∈ S := S.max'_mem hs
  obtain ⟨p,hpd,hp⟩ := h d hd
  refine ⟨p,?_⟩
  rw [Finset.sum_eq_single d, hpd]
  · intro i hi hid
    exact hp i hi (lt_of_le_of_ne (S.le_max' i hi) hid)
  · intro hn
    exact False.elim (hn hd)

/-- A row vanishing on every square column and negative on the full column
    separates a sum containing the full column from every square combination. -/
theorem marked_row (S : Finset ℕ) (v : ℕ → ZMod 2) (w : ZMod 2)
    (hw : w=1) (hz : ∀ i ∈ S, v i=0) :
    (∑ i ∈ S, v i)+w=1 := by
  rw [Finset.sum_eq_zero hz, hw, zero_add]

/-- Direct residue computations for the marked p=19 class. -/
theorem p19_mark_arithmetic :
    ((-2 : ℤ)^9)%19=1 ∧ (2^13+1)*13%19=14 ∧ (14:ℕ)^9%19=18 ∧
      (((-2 : ℤ)^7-1)*6)%19=5 ∧
      (((-2 : ℤ)^4-1)*5)%19=18 := by norm_num

/-- Gaussian elimination with columns visited from high bit to low bit. -/
def pivots : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | k+1, rows =>
      match rows.find? (fun r => r.testBit k) with
      | none => pivots k rows
      | some p => 1 + pivots k ((rows.erase p).map fun r =>
          if r.testBit k then r ^^^ p else r)

def rows32 : List ℕ :=
  [4285178157,730074200,357699873,366239787,1471860747,3788375546,707367629,
   2684397563,2460573427,556790349,4196521627,3995752838,3331814307,
   4251793024,3755234794,381802677,599132051,715319796,764116628,
   942823744,3634012290,1537655878,1641572130,3922842438,716097978,
   3607952305,734330043,877739502,377398056,4200864160,2632892182,620915353]

def rows16 : List ℕ :=
  [39316,6059,7095,8361,25146,15727,20415,56327,46790,22046,61900,46759,
   20081,36338,27704,30432]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem square_block_rows32 : pivots 32 rows32=32 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem square_block_rows16 : pivots 16 rows16=16 := by decide

theorem exact_anchor_shape :
    (5645881393 : ℕ)^2 = 31875976703823620449 ∧
    2*19^15 ≤ 31875976703823620449 ∧ 31875976703823620449 < 3*19^15 ∧
    6*2^64 ≤ 4*31875976703823620449 ∧ 4*31875976703823620449 < 7*2^64 ∧
    (5645881393 : ℕ)^2 % 18 = 13 := by norm_num

theorem exact_large_panel_shape :
    (7402395 : ℕ)^2=54795451736025 ∧
      6*2^45 ≤ 4*54795451736025 ∧ 4*54795451736025 < 7*2^45 := by norm_num

end Yamamura.Research.MixedSquareAtomRank
