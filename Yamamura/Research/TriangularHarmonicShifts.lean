module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting distinct exponents for harmonic auxiliary polynomials

The exponent sets are unions, so repetitions from collisions between
the shifts have already been removed. Their increments decrease, giving
a lower bound on all the triangular layers at once and an upper bound on
the residues used at each derivative order. The final section counts
conjugates and depths in products over a subgroup.
-/

@[expose] public section

namespace Yamamura.Research.TriangularHarmonicShifts

open Finset

variable {d j L E A D : ℕ}

/-- The first k translates of S, repetitions counted once. -/
def seg (S : Finset (ZMod d)) (a : ZMod d) (k : ℕ) : Finset (ZMod d) :=
  (range k).biUnion fun i ↦ S.image fun s ↦ s + i * a

theorem mem_seg {S : Finset (ZMod d)} {a x : ZMod d} {k : ℕ} :
    x ∈ seg S a k ↔ ∃ i : ℕ, i < k ∧ ∃ s ∈ S, s + i * a = x := by
  simp only [seg, mem_biUnion, mem_range, mem_image]

private theorem step (S : Finset (ZMod d)) (a : ZMod d) (k : ℕ) :
    seg S a k ⊆ seg S a (k+1) := by
  intro x hx
  obtain ⟨i, hi, hs⟩ := mem_seg.mp hx
  exact mem_seg.mpr ⟨i, by omega, hs⟩

/-- Every newly occupied point came from a newly occupied point one
step earlier. This holds even when the progression wraps modulo d. -/
theorem decreasing (S : Finset (ZMod d)) (a : ZMod d) (k : ℕ) :
    #(seg S a (k+2) \ seg S a (k+1)) ≤ #(seg S a (k+1) \ seg S a k) := by
  apply card_le_card_of_injOn (fun x ↦ x - a) _ (sub_left_injective.injOn)
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  obtain ⟨i, hi, s, hs, hx⟩ := mem_seg.mp hx
  have hk : i = k+1 := by
    by_contra h
    exact hn (mem_seg.mpr ⟨i, by omega, s, hs, hx⟩)
  subst i
  refine mem_sdiff.mpr ⟨mem_seg.mpr ⟨k, by omega, s, hs, ?_⟩, ?_⟩
  · dsimp only
    rw [← hx, Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_sub_cancel_right]
  · intro h
    obtain ⟨i, hi, y, hy, he⟩ := mem_seg.mp h
    apply hn
    refine mem_seg.mpr ⟨i+1, by omega, y, hy, ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, he, sub_add_cancel]

private theorem ratio_step (S : Finset (ZMod d)) (a : ZMod d) (k : ℕ) :
    k * #(seg S a (k+1)) ≤ (k+1) * #(seg S a k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := card_sdiff_add_card_eq_card (step S a k)
    have h₂ := card_sdiff_add_card_eq_card (step S a (k+1))
    rw [show k+1+1 = k+2 from rfl] at h₂
    have hs : #(seg S a (k+2)) + #(seg S a k) ≤ 2 * #(seg S a (k+1)) := by
      have := decreasing S a k
      omega
    nlinarith only [ih, Nat.mul_le_mul_left (k+1) hs]

/-- Bound the cost of increasing the length of a block by r. -/
theorem expand (S : Finset (ZMod d)) (a : ZMod d) (A r : ℕ) :
    A * #(seg S a (A+r)) ≤ (A+r) * #(seg S a A) := by
  by_cases ha : A = 0
  · simp [ha]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc]
    have hs := ratio_step S a (A+r)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < A+r by omega)
    nlinarith only [Nat.mul_le_mul_left A hs, Nat.mul_le_mul_left (A+r+1) ih]

/-- Sum the lengths of the distinct supports of all triangular layers. -/
theorem triangle (S : Finset (ZMod d)) (a : ZMod d) (L : ℕ) :
    (L+1) * #(seg S a L) ≤ 2 * ∑ i ∈ range (L+1), #(seg S a i) := by
  induction L with
  | zero => simp [seg]
  | succ L ih =>
    rw [sum_range_succ]
    nlinarith only [ih, ratio_step S a L]

/-- Horizontal exponents i+bj modulo d. -/
def residues (d j A L : ℕ) : Finset (ZMod d) :=
  seg ((range A).image (fun i : ℕ ↦ (i : ZMod d))) j L

/-- All distinct exponents of the form i+bj+ud for a fixed harmonic degree. -/
def shifts (d j A E L : ℕ) : Finset ℕ :=
  (range L).biUnion fun b ↦ (range A).biUnion fun i ↦
    (range E).image fun u ↦ i + b * j + u * d

theorem mem_residues {x : ZMod d} :
    x ∈ residues d j A L ↔ ∃ b < L, ∃ i < A, ((i + b * j : ℕ) : ZMod d) = x := by
  rw [residues, mem_seg]
  simp only [mem_image, mem_range, Nat.cast_add, Nat.cast_mul]
  constructor
  · rintro ⟨b, hb, _, ⟨i, hi, rfl⟩, he⟩
    exact ⟨b, hb, i, hi, he⟩
  · rintro ⟨b, hb, i, hi, he⟩
    exact ⟨b, hb, i, ⟨i, hi, rfl⟩, he⟩

private theorem transpose (d j A L : ℕ) :
    residues d j A L = seg ((range L).image (fun b : ℕ ↦ (b : ZMod d) * (j : ZMod d))) 1 A := by
  ext x
  rw [mem_residues, mem_seg]
  simp only [mem_image, mem_range, Nat.cast_add, Nat.cast_mul, mul_one]
  constructor
  · rintro ⟨b, hb, i, hi, he⟩
    exact ⟨i, hi, _, ⟨b, hb, rfl⟩, (add_comm _ _).trans he⟩
  · rintro ⟨i, hi, _, ⟨b, hb, rfl⟩, he⟩
    exact ⟨b, hb, i, hi, (add_comm _ _).trans he⟩

/-- Every represented residue has at least E distinct integer exponents
above it, even if many pairs (i, b) give the same residue. -/
theorem lift_count (hd : 0 < d) (j A E L : ℕ) :
    #(residues d j A L) * E ≤ #(shifts d j A E L) := by
  have hmap : Set.MapsTo (fun a : ℕ ↦ (a : ZMod d)) ↑(shifts d j A E L)
      ↑(residues d j A L) := by
    intro x hx
    change x ∈ shifts d j A E L at hx
    simp only [shifts, mem_biUnion, mem_image, mem_range] at hx
    obtain ⟨b, hb, i, hi, u, _, rfl⟩ := hx
    exact mem_residues.mpr ⟨b, hb, i, hi, by simp⟩
  rw [card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨b, hb, i, hi, he⟩ := mem_residues.mp hx
  refine le_trans (card_range E).symm.le ?_
  apply card_le_card_of_injOn (fun u ↦ i + b * j + u * d)
  · intro u hu
    refine mem_filter.mpr ⟨?_, ?_⟩
    · exact mem_biUnion.mpr ⟨b, mem_range.mpr hb, mem_biUnion.mpr
        ⟨i, mem_range.mpr hi, mem_image_of_mem _ hu⟩⟩
    · simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] using he
  · exact fun _ _ _ _ heq ↦ Nat.mul_right_cancel hd (add_left_cancel heq)

/-- A triangular degree budget k+b<L retains at least this many
coefficients after *all* duplicate exponents are identified. The summand
at i=L-k counts the possible X powers multiplying H^k. -/
theorem triangular_count (hd : 0 < d) (j A E L : ℕ) :
    (L+1) * #(residues d j A L) * E ≤
      2 * ∑ i ∈ range (L+1), #(shifts d j A E i) := by
  have ht := triangle ((range A).image (fun i : ℕ ↦ (i : ZMod d))) (j : ZMod d) L
  have hs := Nat.mul_le_mul_right E ht
  rw [mul_assoc 2, Finset.sum_mul] at hs
  exact hs.trans (Nat.mul_le_mul_left 2 (sum_le_sum fun i _ ↦ lift_count hd j A E i))

/-- Each derivative order enlarges only the horizontal interval.
Sum its true cost instead of charging the last order D times. -/
theorem conditions (d j A D L : ℕ) :
    2 * A * (∑ r ∈ range D, #(residues d j (A+r) L)) ≤
      (2 * A * D + D * (D-1)) * #(residues d j A L) := by
  have h (r : ℕ) : A * #(residues d j (A+r) L) ≤ (A+r) * #(residues d j A L) := by
    rw [transpose, transpose]
    exact expand _ _ _ _
  have hs := sum_le_sum (s := range D) fun r _ ↦ h r
  rw [← Finset.mul_sum, ← Finset.sum_mul, sum_add_distrib, sum_const, card_range,
    smul_eq_mul] at hs
  rw [← sum_range_id_mul_two]
  nlinarith only [hs]

/-- Strict surplus of actual monomials over derivative constraints.
No separation or coprimality of the two shifts is assumed. -/
theorem surplus (hd : 0 < d) (hA : 0 < A) (hL : 0 < L)
    (h : 2 * A * D + D * (D-1) < A * E * (L+1)) (j : ℕ) :
    (∑ r ∈ range D, #(residues d j (A+r) L)) <
      ∑ i ∈ range (L+1), #(shifts d j A E i) := by
  have hr : 0 < #(residues d j A L) := card_pos.mpr
    ⟨0, mem_residues.mpr ⟨0, hL, 0, hA, by simp⟩⟩
  have h₁ := conditions d j A D L
  have h₂ := Nat.mul_lt_mul_of_pos_right h hr
  have h₃ := Nat.mul_le_mul_left A (triangular_count hd j A E L)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2 * A))
  linarith only [h₁, h₂, h₃]

/-- Parameters for a lower conductor of order at least (q-1)/4.
The caps 91 and 273 are the triangular window counts for j ≤ q
and j < 3q respectively. -/
theorem small_index {q g j : ℕ} (hq : 428080 ≤ q)
    (hg : q-1 ≤ 4*g) (hj : g < j) (hu : j < 3*q) :
    let T := if j ≤ q then 91 else 273
    2*877*637 + 637*(637-1) < 877*124*(13+1) ∧
    637 < j ∧ T*(877-1)+T*(T-1)/2+877 < j ∧
    877-1 + (13-1)*j + (124-1)*q < 637*g := by
  dsimp only
  split <;> norm_num <;> omega

/-- The shorter interval j < q allows index eight at the residual
prime cutoff. The last component is the strict degree inequality. -/
theorem prime_index {q g j : ℕ} (hq : 1284239 ≤ q)
    (hg : q-1 ≤ 8*g) (hj : g < j) (hu : j < q) :
    ∃ A E L D : ℕ, 0 < A ∧ 0 < E ∧ 0 < L ∧ L < j ∧ 0 < D ∧ D < j ∧
      2*A*D + D*(D-1) < A*E*(L+1) ∧
      (let T := min (E*L) (L*(L+1)/2)
       T*(A-1)+T*(T-1)/2+A < j) ∧
      A-1 + (L-1)*j + (E-1)*q < D*g := by
  by_cases h : 4*j ≤ q
  · refine ⟨303, 9, 35, 133, ?_⟩
    norm_num [min_def]; omega
  by_cases h' : 2*j ≤ q
  · refine ⟨739, 46, 25, 457, ?_⟩
    norm_num [min_def]; omega
  refine ⟨1250, 90, 27, 921, ?_⟩
  norm_num [min_def]; omega

section Orbits

variable {G U : Type*} [CommGroup G] [Fintype G] [Group U] [Fintype U]
  (ι : U →* G) {r : ℕ} (w : G → ℕ)

/-- In the application, w is the depth at one conjugate. The sum on
each translate is the depth of the product over the subgroup. -/
theorem orbit_total :
    ∑ x : G, ∑ u : U, w (x * ι u) = Fintype.card U * ∑ x : G, w x := by
  rw [sum_comm]
  simp_rw [show ∀ u : U, (∑ x : G, w (x * ι u)) = ∑ x : G, w x from
    fun u ↦ Equiv.sum_comp (Equiv.mulRight (ι u)) w]
  rw [sum_const, card_univ, smul_eq_mul]

/-- Any common lower bound on the depths of all these products costs
at least r times that much in the full resultant. -/
theorem orbit_bound (hr : Fintype.card G = r * Fintype.card U)
    {c : ℕ} (hc : ∀ x : G, c ≤ ∑ u : U, w (x * ι u)) :
    r * c ≤ ∑ x : G, w x := by
  have hs := sum_le_sum (s := univ) fun x _ ↦ hc x
  rw [sum_const, card_univ, smul_eq_mul, orbit_total, hr, mul_comm r, mul_assoc] at hs
  exact Nat.le_of_mul_le_mul_left hs Fintype.card_pos

/-- When every translate hits the support, there are at least r
distinct positive-depth entries, regardless of their multiplicities. -/
theorem orbit_support (hr : Fintype.card G = r * Fintype.card U)
    (hc : ∀ x : G, 0 < ∑ u : U, w (x * ι u)) :
    r ≤ #{x : G | 0 < w x} := by
  rw [card_filter]
  refine le_trans (Nat.mul_one r).symm.le (orbit_bound ι
    (fun x ↦ if 0 < w x then 1 else 0) hr ?_)
  intro x
  have hex : ∃ u : U, 0 < w (x * ι u) := by
    by_contra! hn
    have hz := sum_eq_zero (s := univ) fun u _ ↦ Nat.eq_zero_of_le_zero (hn u)
    exact (hc x).ne' hz
  obtain ⟨u, hu⟩ := hex
  exact sum_pos' (fun i _ ↦ Nat.zero_le _) ⟨u, mem_univ _, by simp [hu]⟩

/-- If translations preserving the weights together with the subgroup
cover G, every product has the same depth and the bound is exact. -/
theorem orbit_exact (hr : Fintype.card G = r * Fintype.card U)
    (ht : ∀ x : G, ∃ v : U, ∀ z : G, w (x * z) = w (ι v * z)) (a : G) :
    r * (∑ u : U, w (a * ι u)) = ∑ x : G, w x := by
  have h (x : G) : (∑ u : U, w (x * ι u)) = ∑ u : U, w (ι u) := by
    obtain ⟨v, hv⟩ := ht x
    simp_rw [hv, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft v) (fun u ↦ w (ι u))
  have hs := orbit_total ι w
  simp_rw [h] at hs
  rw [sum_const, card_univ, smul_eq_mul, hr, mul_comm r, mul_assoc] at hs
  rw [h]
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos hs

end Orbits

end Yamamura.Research.TriangularHarmonicShifts
