module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card

/-!
# Finite length comparisons for labelled primitive collision indices

The order-theoretic tensor decomposition and the order-lattice
construction used for actual critical values are in the strategy note.
This module checks the pointwise cap and the even/odd pair extraction.
-/

public section

namespace Yamamura.LabeledPrimitiveTensors

def tensorLength (xs ys : List ℕ) : ℕ :=
  (xs.map fun x => (ys.map (min x)).sum).sum

private theorem min_add_bound (x y z : ℕ) :
    min x (y+z) ≤ min x y + min x z := by omega

theorem min_sum_le_sum_min (x : ℕ) (ys : List ℕ) :
    min x ys.sum ≤ (ys.map (min x)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.sum_cons, List.map_cons]
    exact le_trans (min_add_bound x y ys.sum) (Nat.add_le_add_left ih _)

theorem fitting_cap_le_tensor (xs ys : List ℕ) :
    min xs.sum ys.sum ≤ tensorLength xs ys := by
  unfold tensorLength
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    calc
      min (x+xs.sum) ys.sum ≤ min x ys.sum + min xs.sum ys.sum := by
        simpa [min_comm] using min_add_bound ys.sum x xs.sum
      _ ≤ _ := Nat.add_le_add (min_sum_le_sum_min x ys) ih

theorem annihilator_cap_le_tensor (xs ys : List ℕ) (a b : ℕ)
    (ha : a ≤ xs.sum) (hb : b ≤ ys.sum) :
    min a b ≤ tensorLength xs ys :=
  le_trans (min_le_min ha hb) (fitting_cap_le_tensor xs ys)

private theorem sum_min_le_left (x : ℕ) (ys : List ℕ) :
    (ys.map (min x)).sum ≤ x*ys.length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    exact le_trans (Nat.add_le_add (min_le_left _ _) ih) (by omega)

private theorem sum_min_le_right (x : ℕ) (ys : List ℕ) :
    (ys.map (min x)).sum ≤ ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (min_le_right _ _) ih

theorem tensorLength_le_left (xs ys : List ℕ) :
    tensorLength xs ys ≤ xs.sum*ys.length := by
  induction xs with
  | nil => simp [tensorLength]
  | cons x xs ih =>
    simp only [tensorLength, List.map_cons, List.sum_cons, Nat.add_mul] at *
    exact Nat.add_le_add (sum_min_le_left x ys) ih

theorem tensorLength_le_right (xs ys : List ℕ) :
    tensorLength xs ys ≤ xs.length*ys.sum := by
  induction xs with
  | nil => simp [tensorLength]
  | cons x xs ih =>
    simp only [tensorLength, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul] at *
    exact le_trans (Nat.add_le_add (sum_min_le_right x ys) ih) (by omega)

theorem tensor_positive_iff (xs ys : List ℕ) :
    0 < tensorLength xs ys ↔ 0 < xs.sum ∧ 0 < ys.sum := by
  constructor
  · intro ht
    constructor
    · by_contra h
      have hx : xs.sum=0 := by omega
      have hh := tensorLength_le_left xs ys
      rw [hx, zero_mul] at hh
      omega
    · by_contra h
      have hy : ys.sum=0 := by omega
      have hh := tensorLength_le_right xs ys
      rw [hy, mul_zero] at hh
      omega
  · intro ⟨hx,hy⟩
    exact lt_of_lt_of_le (lt_min hx hy) (fitting_cap_le_tensor xs ys)

/-- A marked even-total column has two labels with opposite binary
characters: both the marked and unmarked subsets meet the column. -/
theorem unlike_labels_of_even_total {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (ht : t ⊆ s) (hs : Even s.card) (ho : Odd t.card) :
    ∃ i ∈ t, ∃ j ∈ s, j ∉ t := by
  have hn : t.Nonempty := by
    by_contra h
    have hz : t.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    exact (by decide : ¬ Odd (0 : ℕ)) (hz ▸ ho)
  have hne : t ≠ s := by
    intro h
    exact (Nat.not_even_iff_odd.mpr (h ▸ ho)) hs
  have hdiff : (s \ t).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm ht h))
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hdiff
  exact ⟨i,hi,j,(Finset.mem_sdiff.mp hj).1,(Finset.mem_sdiff.mp hj).2⟩

/-- The E-local witness at 71 has two negative characters, hence
a square rational unit. -/
theorem rationally_silent_character_word :
    (43^35 : ℕ) % 71 = 1 ∧ (67^35 : ℕ) % 71 = 70 ∧
    (21^35 : ℕ) % 71 = 70 ∧ (43*67*21 : ℕ)^35 % 71 = 1 := by decide

/-- The nontrivial cap at n=25 permits the extra class 31;
that class is still a square at the rationally silent prime 79. -/
theorem rationally_silent_with_nontrivial_cap :
    (7^39 : ℕ) % 79 = 78 ∧ (48^39 : ℕ) % 79 = 78 ∧
    (7*48 : ℕ)^39 % 79 = 1 ∧ (30^2 : ℕ) % 79 = 31 := by decide

/-- An integer smaller than this threshold cannot have two
factors (including a repeated factor) both strictly above B. -/
theorem above_cutoff_product (B p q : ℕ) (hp : B < p) (hq : B < q) :
    (B+1)^2 ≤ p*q := by
  simpa only [pow_two] using
    (Nat.mul_le_mul (Nat.succ_le_of_lt hp) (Nat.succ_le_of_lt hq))

/-- The two negative relative characters at 349 and an explicit
square root of the probe norm on the crossed prime 31. -/
theorem residue_square_probe_constants :
    (253^174 : ℕ) % 349 = 348 ∧ (187^174 : ℕ) % 349 = 348 ∧
    (15^2 : ℕ) % 31 = 349 % 31 := by decide

/-- The three q=953 positive unit mod-4 masks are independent.
The seven nonempty binary sums are computed separately. -/
theorem q953_positive_masks_independent :
    (46 : ℕ) ≠ 0 ∧ (23 : ℕ) ≠ 0 ∧ (92 : ℕ) ≠ 0 ∧
    Nat.xor 46 23 ≠ 0 ∧ Nat.xor 46 92 ≠ 0 ∧ Nat.xor 23 92 ≠ 0 ∧
    Nat.xor (Nat.xor 46 23) 92 ≠ 0 := by decide

def q331Mask (a : Nat) : Nat :=
  ((List.range 11).map fun j =>
    let parity := ((List.range 330).foldl (fun s k =>
      let r := 3^k % 331
      if k % 11 = j && r * 2 < 331 then s + a*r/331 else s) 0) % 2
    parity * 2^j).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 512 in
/-- Exact signs by Gaussian-period coset for a circular-unit basis
at conductor 331. The first entry is the constant sign of -1. -/
theorem q331_circular_sign_masks :
    2047 :: [3,5,7,9,15,17,19,23,25,29].map q331Mask =
      [2047,552,46,1036,828,575,588,1097,782,943,200] := by decide

def maskSums : List Nat → List Nat
  | [] => [0]
  | v :: vs => let s := maskSums vs; s ++ s.map (Nat.xor v)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- No nonempty subset of the eleven displayed masks xors to zero. -/
theorem q331_circular_sign_rank :
    ((maskSums [2047,552,46,1036,828,575,588,1097,782,943,200]).filter
      (fun s => s == 0)).length = 1 := by decide

/-- The full composite control retains a nonzero cubic local sign
although its rational norm is a unit square at 461. -/
theorem q441_full_composite_sign :
    (391^230 : ℕ) % 461 = 1 ∧ (453^230 : ℕ) % 461 = 460 ∧
    (277^230 : ℕ) % 461 = 460 ∧ (391*453*277 : ℕ)^230 % 461 = 1 :=
  by decide

end Yamamura.LabeledPrimitiveTensors
