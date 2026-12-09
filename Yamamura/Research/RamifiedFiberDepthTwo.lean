module

public import Yamamura.Research.RamifiedActualFiberDiscr
import all Yamamura.Research.RamifiedFiberTransfer
import all Yamamura.Research.RamifiedShallowSquareClass
import all Yamamura.Research.PAdicBandReduction
import Mathlib.Tactic

public noncomputable section

namespace Yamamura.Research.RamifiedFiberDepthTwo

open Polynomial Finset
open scoped NNReal Classical
open P37CriticalGeometry RamifiedFiberTransfer RamifiedShallowSquareClass PAdicBandReduction

variable {p : ℕ} [Fact p.Prime]
local notation "E" => PadicAlgCl p
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((p : ℕ) : E)

private theorem vp_pos : 0<v P := by
  rw [PadicAlgCl.valuation_p]
  exact one_div_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

private theorem vp_lt_one : v P<1 := by
  rw [PadicAlgCl.valuation_p,div_lt_iff₀]
  · simp only [one_mul]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  · exact_mod_cast (Fact.out : p.Prime).pos

theorem cleval_le_one {n : ℕ} {x : E} (hx : v x≤1) : v (cleval n x)≤1 := by
  unfold cleval clearedTruncatedLog
  simp only [Polynomial.map_add,Polynomial.map_sum,Polynomial.map_C,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Int.coe_castRingHom,Int.cast_natCast,eval_add,
    eval_finsetSum,eval_C,eval_mul,eval_pow,eval_X]
  apply (Valuation.map_add v _ _).trans
  apply max_le (nat_val_le_one _)
  apply Valuation.map_sum_le
  intro k hk
  rw [map_mul,map_pow]
  exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le hx)).trans (nat_val_le_one _)

/-- An exact valuation of two for the tame resultant, plus two
distinct nonidentity evaluations with valuation at least one,
rules out every depth-two root. No tame splitting over Q_p is needed. -/
theorem shallow_of_two_roots (n m : ℕ) (hm : 0<m)
    (h0 : v (cleval n (1:E))=1)
    (w₁ w₂ : E) (hw1 : w₁^m=1) (hw2 : w₂^m=1)
    (hn1 : w₁≠1) (hn2 : w₂≠1) (hw : w₁≠w₂)
    (hv1 : v (cleval n w₁)≤v P) (hv2 : v (cleval n w₂)≤v P)
    (hr : v (sourceResultant n m : E)=(v P)^2) :
    ∀ z : E, z^m=1 → (v P)^2 < v (cleval n z) := by
  intro z hz
  by_cases h1 : z=1
  · rw [h1,h0]
    rw [pow_two]
    exact (mul_lt_of_lt_one_right (vp_pos (p:=p)) (vp_lt_one (p:=p))).trans (vp_lt_one (p:=p))
  let T := (geom E m).roots.toFinset
  let f (z : E) := v (cleval n z)
  have hmT {z : E} (hz : z^m=1) (h1 : z≠1) : z∈T := by
    apply Multiset.mem_toFinset.mpr
    exact (mem_roots (geom_monic hm).ne_zero).2 ((geom_isRoot_iff hm z).2 ⟨hz,h1⟩)
  have hf1 (x : E) (hx : x∈T) : f x≤1 := by
    have hrx := (mem_roots (geom_monic hm).ne_zero).1 (Multiset.mem_toFinset.mp hx)
    exact cleval_le_one (root_v_one hm.ne' ((geom_isRoot_iff hm x).1 hrx).1).le
  have hZ : z∈T := hmT hz h1
  have hProd : ∏ x ∈ T, f x=(v P)^2 := by
    rw [resultant_eval_cast n m hm,geom_product_finset hm,map_prod] at hr
    exact hr
  obtain ⟨w,hwT,hwZ,hwV⟩ : ∃ w∈T, w≠z ∧ f w≤v P := by
    by_cases hr1 : w₁=z
    · exact ⟨w₂,hmT hw2 hn2,fun he => hw (hr1.trans he.symm),hv2⟩
    · exact ⟨w₁,hmT hw1 hn1,hr1,hv1⟩
  have hwT' : w∈T.erase z := mem_erase.mpr ⟨hwZ,hwT⟩
  rw [← mul_prod_erase T f hZ,← mul_prod_erase (T.erase z) f hwT'] at hProd
  by_contra! hz2
  have hp1 : (∏ x ∈ (T.erase z).erase w, f x)≤1 := by
    apply prod_le_one
    intro x hx
    exact hf1 x (mem_of_mem_erase (mem_of_mem_erase hx))
  have hle : f z*(f w*∏ x ∈ (T.erase z).erase w, f x) ≤ (v P)^2 * v P := by
    apply mul_le_mul' hz2
    exact (mul_le_of_le_one_right' hp1).trans hwV
  rw [hProd] at hle
  exact (not_le_of_gt (mul_lt_of_lt_one_right (pow_pos (vp_pos (p:=p)) _) (vp_lt_one (p:=p)))) hle

/-- Recover the multiplicative valuation of any integral local unit
from its nonzero reduction in ZMod p. -/
theorem int_unit_valuation {U : ℤ} (hU : (U : ZMod p)≠0) :
    v (U:E)=1 := by
  have hn : ¬(p:ℤ)∣U := fun h => hU ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h)
  have hnorm : ‖(U : ℚ_[p])‖=1 := le_antisymm (Padic.norm_int_le_one _)
    (not_lt.mp (fun h => hn (Padic.norm_intCast_lt_one_iff.mp h)))
  apply NNReal.eq
  rw [← map_intCast (algebraMap ℚ_[p] E),PadicAlgCl.valuation_coe,PadicAlgCl.norm_extends]
  exact hnorm

/-- If an integer has nonsquare residue mod p, it cannot be a
square in Q_p. An assumed square root has norm at most one and
therefore reduces in ZMod p. -/
theorem padic_int_nonsquare_of_residue (U : ℤ) (hU : ¬ IsSquare (U : ZMod p)) :
    ¬ IsSquare (U : ℚ_[p]) := by
  intro h
  obtain ⟨x,hx⟩ := h
  have hL : ‖x‖≤1 := by
    by_contra! hX
    have hh : 1<‖x*x‖ := by rw [norm_mul]; nlinarith
    rw [← hx] at hh
    exact (not_lt_of_ge (Padic.norm_int_le_one U)) hh
  let y : ℤ_[p] := ⟨x,hL⟩
  have hy : (U : ℤ_[p])=y*y := by
    apply Subtype.ext
    rw [PadicInt.coe_intCast,PadicInt.coe_mul]
    exact hx
  have hh := (show IsSquare (U : ℤ_[p]) from ⟨y,hy⟩).map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  exact hU (by simpa only [map_intCast] using hh)

end Yamamura.Research.RamifiedFiberDepthTwo
