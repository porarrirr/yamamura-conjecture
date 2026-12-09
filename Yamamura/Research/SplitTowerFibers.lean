module

public import Yamamura.Research.SplitTowerScalar
public import Mathlib.Data.Nat.Prime.Basic
import all Yamamura.Research.RamifiedSplitPadic
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset
open scoped NNReal

namespace Yamamura.Research.SplitTowerFibers

open P37SplitSeed SplitTowerScalar RamifiedActualDifference RamifiedSplitPadic RamifiedActualLayerPartition

variable {p : ℕ} [Fact p.Prime]

local notation "E" => (PadicAlgCl p)
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((p : ℕ) : E)

theorem vp_lt_one : v P < 1 := by
  rw [PadicAlgCl.valuation_p]
  have hp : p.Prime := Fact.out
  have h0 : (0 : ℝ≥0)<p := by exact_mod_cast hp.pos
  have h1 : (1 : ℝ≥0)<p := by exact_mod_cast hp.one_lt
  exact (div_lt_one₀ h0).mpr h1

theorem vint_unit {a : ℤ_[p]} (ha : IsUnit a) :
    v (intToAlgCl p a) = 1 := by
  apply NNReal.eq
  rw [PadicAlgCl.valuation_coe]
  have h : ‖((a : ℚ_[p]) : E)‖ = 1 := by
    rw [PadicAlgCl.norm_extends,PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.mp ha
  exact h

theorem scalar_unit_of_seed_unit {m r : ℕ} (hm : m<p) (hsplit : m∣p-1)
    (hr : 1≤r) (w : ℤ_[p]) (hw : w^m=1)
    (hu : PadicInt.toZMod (harmonicSeed m w)≠0) :
    v (normalizedTargetValue p r (m*p^r) (intToAlgCl p w)) = 1 := by
  rw [actual_scalar hm r w (split_root_pow hsplit hw)]
  apply vint_unit
  apply isUnit_of_red_ne_zero
  simpa only [scalar_red m r hr w] using hu

private theorem unit_diff_le_one {N : ℕ} {w t : E} (hw : v w≤1) (ht : v t≤1) :
    v (unitDiff p N w t) ≤ 1 := by
  unfold unitDiff
  apply Valuation.map_sum_le v
  intro j hj
  have hj' := (mem_filter.mp hj).2
  have hjunit : IsUnit (j : ℤ_[p]) := by
    apply isUnit_of_red_ne_zero
    rw [map_natCast,ne_eq,CharP.cast_eq_zero_iff (ZMod p) p]
    exact hj'
  have hjv : v (j : E)=1 := by rw [← map_natCast (intToAlgCl p)]; exact vint_unit hjunit
  rw [div_eq_mul_inv,map_mul,map_inv₀,hjv,inv_one,mul_one]
  apply (Valuation.map_sub v _ _).trans
  apply max_le
  · rw [map_pow,map_mul]
    exact pow_le_one₀ zero_le ((mul_le_of_le_one_right' ht).trans hw)
  · rw [map_pow]
    exact pow_le_one₀ zero_le hw

/-- Every pure p-power root has the identity scalar residue. -/
theorem identity_fiber_precision (m r : ℕ) (η : E) (hη : η^(p^r)=1) :
    v (normalizedTargetValue p r (m*p^r) η -
       normalizedTargetValue p r (m*p^r) (1:E)) ≤ v P := by
  have hp : p.Prime := Fact.out
  have hηv : v η=1 := by
    have hh := congrArg v hη
    rw [map_pow,map_one] at hh
    exact (pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero _ hp.ne_zero)).mp hh
  let N := m*p^r
  let a : E := normalizedTargetValue p r N 1
  let b : E := normalizedTargetValue p r N η-a
  change v b ≤ v P
  have hdiff : v b≤v P := by
    have hs := scaled_criticalDiff_layers p m 0 0 r hp.pos (1:E) η hη
    simp only [Nat.zero_add] at hs
    have hd : b=P^r*criticalDiff N 1 η := by
      unfold b a normalizedTargetValue
      rw [← mul_sub,← one_mul η,target_eval_difference,one_mul]
    rw [hd,hs]
    apply Valuation.map_sum_le v
    intro j hj
    have hj' := mem_range.mp hj
    rw [map_mul,map_pow]
    have hi : v (unitDiff p (m*p^(r-j)) ((1:E)^(p^j)) (η^(p^j)))≤1 := by
      apply unit_diff_le_one
      · simp
      · simp [hηv]
    apply (mul_le_of_le_one_right' hi).trans
    simpa only [pow_one] using pow_le_pow_of_le_one zero_le (vp_lt_one (p := p)).le (by omega : 1≤r-j)
  exact hdiff

/-- If the identity scalar is a unit, the entire pure p-power fiber is a unit. -/
theorem identity_fiber (m r : ℕ) (η : E) (hη : η^(p^r)=1)
    (hbase : v (normalizedTargetValue p r (m*p^r) (1:E))=1) :
    v (normalizedTargetValue p r (m*p^r) η)=1 := by
  let N := m*p^r
  let a : E := normalizedTargetValue p r N 1
  let b : E := normalizedTargetValue p r N η-a
  have hdiff : v b≤v P := identity_fiber_precision m r η hη
  have he : normalizedTargetValue p r N η=a+b := by unfold a b; ring
  rw [he,Valuation.map_add_eq_of_lt_left v (hdiff.trans_lt (by simpa [a,N,hbase] using vp_lt_one (p := p)))]
  exact hbase

/-- The nonidentity fiber changes the actual normalized scalar by at
most the norm of p²; in particular this retains its first unit digit
even at a shallow singular seed. -/
theorem nonidentity_fiber_precision (h3 : 3≤p) {m r : ℕ}
    (hmn : ¬p∣m) (w : ℤ_[p]) (hw : w^m=1)
    (hred0 : PadicInt.toZMod w≠0) (hred1 : PadicInt.toZMod w≠1)
    (η : E) (hη : η^(p^r)=1) :
    v (normalizedTargetValue p r (m*p^r) (intToAlgCl p w*η) -
       normalizedTargetValue p r (m*p^r) (intToAlgCl p w)) ≤ (v P)^2 := by
  have hp : p.Prime := Fact.out
  by_cases hη1 : η=1
  · simp [hη1]
  have hoo := orderOf_dvd_of_pow_eq_one hη
  obtain ⟨s,hs,hos⟩ := (Nat.dvd_prime_pow hp).mp hoo
  have hs0 : 0<s := by
    by_contra! hn
    have h : s=0 := by omega
    rw [h,pow_zero] at hos
    exact hη1 (orderOf_eq_one_iff.mp hos)
  let h := s-1
  let d := r-s
  have hsh : h+1=s := by dsimp [h]; omega
  have hrd : d+(h+1)=r := by dsimp [d]; omega
  have hprim : IsPrimitiveRoot η (p^(h+1)) := by
    rw [hsh,← hos]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨k,hk1,hk3,hkp,hvd,hidx,hmax⟩ :=
    valuation_split_padic_difference p h3 m 0 d h w η hw hred0 hred1 hmn hprim
  rw [Nat.zero_add,hrd] at hvd
  rw [hvd]
  have hηv : v η=1 := by
    have hh := congrArg v hη
    rw [map_pow,map_one] at hh
    exact (pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero _ hp.ne_zero)).mp hh
  have hδ : v (η^(p^h)-1)≤1 :=
    (Valuation.map_sub v _ _).trans (by rw [map_pow,hηv,one_pow,map_one,max_self])
  apply (mul_le_of_le_one_right' (pow_le_one₀ zero_le hδ)).trans
  exact pow_le_pow_of_le_one zero_le (vp_lt_one (p := p)).le
    (by omega : 2≤0+2*d+2)

/-- Every point above a nonidentity split shallow seed has its scalar's
exact valuation; no cancellation can arise in the ramified fiber. -/
theorem nonidentity_fiber (h3 : 3≤p) {m r : ℕ} (hm : m<p) (hsplit : m∣p-1)
    (hmn : ¬p∣m) (hr : 2≤r) (w : ℤ_[p]) (hw : w^m=1)
    (hred0 : PadicInt.toZMod w≠0) (hred1 : PadicInt.toZMod w≠1)
    (hshallow : PadicInt.toZModPow 2 (harmonicSeed m w)≠0)
    (η : E) (hη : η^(p^r)=1) :
    v (normalizedTargetValue p r (m*p^r) (intToAlgCl p w*η)) =
      if PadicInt.toZMod (harmonicSeed m w)=0 then v P else 1 := by
  let F : E → E := normalizedTargetValue p r (m*p^r)
  have hscalar := actual_scalar_valuation hm hsplit hr w hw hred1 hshallow
  change v (F (intToAlgCl p w)) = _ at hscalar
  change v (F (intToAlgCl p w*η)) = _
  rw [← hscalar]
  have hb := nonidentity_fiber_precision h3 hmn w hw hred0 hred1 η hη
  have hv2 : (v P)^2 < v P := by
    have hv0 : 0 < v P := by
      rw [PadicAlgCl.valuation_p]
      exact one_div_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
    rw [pow_two]
    exact mul_lt_of_lt_one_right hv0 (vp_lt_one (p := p))
  have hl : v (F (intToAlgCl p w*η)-F (intToAlgCl p w)) < v (F (intToAlgCl p w)) := by
    rw [hscalar]
    split
    · exact hb.trans_lt hv2
    · exact hb.trans_lt (hv2.trans (vp_lt_one (p := p)))
  conv_lhs =>
    rw [show F (intToAlgCl p w*η) = F (intToAlgCl p w) +
      (F (intToAlgCl p w*η)-F (intToAlgCl p w)) by ring]
  exact Valuation.map_add_eq_of_lt_left v hl

end Yamamura.Research.SplitTowerFibers
