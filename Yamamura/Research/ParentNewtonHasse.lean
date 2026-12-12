module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

public section

namespace Yamamura.Research.ParentNewtonHasse

open Finset

/-- At a strict depth boundary the subset of the lowest depths is the
unique contributor at the minimal coefficient valuation. -/
theorem strict_boundary_unique_sum {ι : Type*} [DecidableEq ι]
    (A B : Finset ι) (d : ι → ℕ) (t : ℕ) (hcard : A.card = B.card)
    (hlo : ∀ i ∈ A, d i ≤ t) (hhi : ∀ i ∈ B, i ∉ A → t < d i)
    (hne : A ≠ B) : ∑ i ∈ A, d i < ∑ i ∈ B, d i := by
  have hd : (A \ B).card = (B \ A).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard
  have hsub : ¬ B ⊆ A := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
  have hpos : 0 < (B \ A).card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hsub)
  have ha : ∑ i ∈ A \ B, d i ≤ ∑ _i ∈ A \ B, t :=
    Finset.sum_le_sum fun i hi => hlo i (Finset.mem_sdiff.mp hi).1
  have hb : (∑ _i ∈ B \ A, (t+1)) ≤ ∑ i ∈ B \ A, d i :=
    Finset.sum_le_sum fun i hi => hhi i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  simp only [Finset.sum_const, Nat.nsmul_eq_mul] at ha hb
  have hlt : (∑ i ∈ A \ B, d i) < ∑ i ∈ B \ A, d i := by
    rw [hd] at ha
    rw [Nat.mul_add, Nat.mul_one] at hb
    omega
  have hA : (∑ i ∈ A \ B, d i) + ∑ i ∈ A ∩ B, d i = ∑ i ∈ A, d i := by
    rw [← Finset.sum_union]
    · congr 1
      ext i
      simp
    · exact Finset.disjoint_left.mpr fun i hi hj =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2
  have hB : (∑ i ∈ B \ A, d i) + ∑ i ∈ A ∩ B, d i = ∑ i ∈ B, d i := by
    rw [← Finset.sum_union]
    · congr 1
      ext i
      simp
      tauto
    · exact Finset.disjoint_left.mpr fun i hi hj =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).1
  omega

/-- An odd relative Frobenius orbit contributes the same determinant-character
parity as its number of geometric slots each charged at the parent degree. -/
theorem odd_relative_trace_parity (f r : ℕ) (hr : r % 2 = 1) :
    (f*r-1)%2 = ((f-1)*r)%2 := by
  cases f with
  | zero => simp
  | succ f =>
    simp only [Nat.succ_sub_one, Nat.succ_mul]
    have hp : 0 < r := by omega
    have he : f*r+r-1 = f*r+(r-1) := by omega
    rw [he]
    omega

/-- The exponent applied to a unit at odd depth is (k−1), and for a unit at
even depth is k. This normalizes their product uniformly for all k. -/
theorem character_product_reduce {G : Type*} [CommGroup G]
    (o e : G) (k : ℕ) (ho : o^2=1) (he : e^2=1) :
    o^(k-1)*e^k = if k%2=0 then (if k=0 then 1 else o) else e := by
  have hp (x : G) (hx : x^2=1) (j : ℕ) : x^j = x^(j%2) := by
    have hj : j=j%2+2*(j/2) := (Nat.mod_add_div j 2).symm
    conv_lhs => rw [hj]
    rw [pow_add, pow_mul, hx, one_pow, mul_one]
  rw [hp o ho, hp e he]
  by_cases hk : k%2=0
  · rw [ite_eq_left hk, hk, pow_zero, mul_one]
    by_cases hz : k=0
    · simp [hz]
    · rw [ite_eq_right hz]
      have hm : (k-1)%2=1 := by omega
      simp [hm]
  · rw [ite_eq_right hk]
    have h1 : k%2=1 := by omega
    have h0 : (k-1)%2=0 := by omega
    simp [h0,h1]

/-- If the total unit twist is a square, the normalized ratio of the
two Hasse products is its character on the odd-depth slots alone. -/
theorem square_total_twist_ratio {G : Type*} [CommGroup G]
    (o e tO tE : G) (k : ℕ) (ht : tO^2=1)
    (hs : tO*tE=1) (hz : k=0 → tO=1) :
    (o*tO)^(k-1)*(e*tE)^k = (o^(k-1)*e^k)*tO := by
  have hte : tE=tO := mul_left_cancel (hs.trans (by simpa [pow_two] using ht.symm))
  have hu : tO^(k-1)*tE^k=tO := by
    rw [hte, character_product_reduce tO tO k ht ht]
    by_cases h : k=0
    · simp [h,hz h]
    · simp [h]
  calc
    _ = (o^(k-1)*e^k)*(tO^(k-1)*tE^k) := by
      rw [mul_pow (o) tO, mul_pow e tE]
      ac_rfl
    _ = _ := by rw [hu]

/-- When the parent degree is 2 mod 4, the rational lower/upper valuation
difference is 2 mod 4 exactly at odd total parent-normalized depth. -/
theorem layer_difference_mod_four {f : ℤ} (hf : f%4=2) (a b : ℤ) :
    (f*(b-a))%4=2 ↔ (a+b)%2=1 := by
  have hm : (f*(b-a))%4=(2*(b-a))%4 := by
    rw [Int.mul_emod f (b-a),Int.mul_emod (2:ℤ) (b-a),hf]
    rfl
  rw [hm]
  omega

/-- At odd residue degree, a conjugate pair contributes odd rational
valuation exactly when its inverse depth gap is odd. -/
theorem odd_degree_pair_parity (g a b : ℤ) (hg : g%2=1) :
    (g*(a+b))%2=(a-b)%2 := by
  rw [Int.mul_emod, hg, one_mul, Int.emod_emod]
  omega

/-- Reversing an inverse representative changes the half-gap parity
by the parity of its gap; the angular marker changes by the same sign. -/
theorem inverse_orientation_half_gap (D g d : ℤ) (hD : D%2=0) (hg : g%2=1) :
    ((D-2*(g*d))/2+d)%2=(D/2)%2 := by
  have hh : (D-2*(g*d))/2=D/2-g*d := by omega
  rw [hh]
  have hm : (g*d)%2=d%2 := by rw [Int.mul_emod,hg,one_mul,Int.emod_emod]
  omega

end Yamamura.Research.ParentNewtonHasse
