module

public import Yamamura.Research.P37TowerScalar
public import Mathlib.Data.Nat.Prime.Basic
import all Yamamura.Research.RamifiedSplitPadic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset
open scoped Yamamura.Research.P37SplitSeed NNReal

namespace Yamamura.Research.P37TowerRootValues

open P37SplitSeed P37TowerScalar RamifiedActualDifference RamifiedActualLayerPartition RamifiedSplitPadic

abbrev E := PadicAlgCl 37
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => (((37 : ℕ) : E))

theorem vp_lt_one : v P < 1 := by
  rw [PadicAlgCl.valuation_p]
  norm_num

theorem vint_unit {a : ℤ_[37]} (ha : IsUnit a) :
    v (intToAlgCl 37 a) = 1 := by
  apply NNReal.eq
  rw [PadicAlgCl.valuation_coe,intToAlgCl,RingHom.comp_apply,PadicInt.Coe.ringHom_apply]
  change ‖((a : ℚ_[37]) : E)‖ = 1
  rw [PadicAlgCl.norm_extends,PadicInt.norm_coe]
  exact PadicInt.isUnit_iff.mp ha

theorem root0 : root 0 = 1 := by
  let S := ∑ a ∈ range 9, (root 0)^a
  have hs : IsUnit S := by
    apply isUnit_of_red_ne_zero
    have hx : PadicInt.toZMod (root 0) = 1 :=
      (root_red 0).trans (by decide +kernel)
    simp [S,hx]
    decide +kernel
  have hd : S*(root 0-1)=0 := by
    rw [show S*(root 0-1)=(root 0)^9-1 from geom_sum_mul _ _,root_pow,sub_self]
  exact sub_eq_zero.mp (hs.mul_left_cancel (hd.trans (mul_zero _).symm))

theorem scalar_valuation (r : ℕ) (hr : 2≤r) (i : Fin 9) :
    v (normalizedTargetValue 37 r (9*37^r) (intToAlgCl 37 (root i))) =
      if i = 6 then v P else 1 := by
  rw [normalized_scalar_value _ _ (root_pow i)]
  by_cases hi : i=6
  · subst i
    rw [ite_eq_left rfl]
    have hre := normalized_scalar_redPow r hr (6 : Fin 9)
    have hval : (seedValues 6 : ZMod (37^2)) = (37*27 : ZMod (37^2)) := by decide +kernel
    rw [hval] at hre
    have hz : ((37 : ℤ_[37])^2) ∣ normalizedScalar r (root 6) - (37*27 : ℤ_[37]) := by
      apply (redPow_zero_iff_dvd 2 _).mp
      rw [map_sub,hre]
      have hh : PadicInt.toZModPow 2 (37*27 : ℤ_[37]) = (37*27 : ZMod (37^2)) := by
        rw [map_mul,map_ofNat,map_ofNat]
      rw [hh,sub_self]
    obtain ⟨z,hz⟩ := hz
    have hh : normalizedScalar r (root 6) = ((37:ℕ) : ℤ_[37])*(27+37*z) := by
      calc
        _ = (37*27 : ℤ_[37])+ (37 : ℤ_[37])^2*z := sub_eq_iff_eq_add'.mp hz
        _ = _ := by
          change (37*27 : ℤ_[37])+ (37 : ℤ_[37])^2*z = (37 : ℤ_[37])*(27+37*z)
          ring
    have hunit : IsUnit (27+37*z : ℤ_[37]) := by
      apply isUnit_of_red_ne_zero
      rw [map_add,map_mul]
      have h37 : PadicInt.toZMod (37 : ℤ_[37]) = 0 := by
        change PadicInt.toZMod ((37 : ℕ) : ℤ_[37]) = _
        rw [map_natCast]; decide +kernel
      have h27 : PadicInt.toZMod (27 : ℤ_[37]) = (27 : ZMod 37) := map_natCast _ _
      rw [h37,h27,zero_mul,add_zero]
      decide +kernel
    rw [hh,map_mul,Valuation.map_mul,vint_unit hunit,mul_one,map_natCast]
  · rw [ite_eq_right hi]
    apply vint_unit
    apply isUnit_of_red_ne_zero
    have hre : PadicInt.toZMod (normalizedScalar r (root i)) = (seedValues i : ZMod 37) := by
      rw [red_eq_of_redPow_eq (by decide : 0<2) (b := (seedValues i : ℤ_[37]))
        (by simpa using normalized_scalar_redPow r hr i),map_natCast]
    rw [hre]
    exact mt (exceptional_seed i).mp hi

private theorem unit_diff_le_one {N : ℕ} {w t : E} (hw : v w≤1) (ht : v t≤1) :
    v (unitDiff 37 N w t) ≤ 1 := by
  unfold unitDiff
  apply Valuation.map_sum_le v
  intro j hj
  have hj' := (mem_filter.mp hj).2
  have hjunit : IsUnit (j : ℤ_[37]) := by
    apply isUnit_of_red_ne_zero
    rw [map_natCast,ne_eq,CharP.cast_eq_zero_iff (ZMod 37) 37]
    exact hj'
  have hjv : v (j : E) = 1 := by
    rw [← map_natCast (intToAlgCl 37)]
    exact vint_unit hjunit
  rw [div_eq_mul_inv,map_mul,map_inv₀,hjv,inv_one,mul_one]
  exact (Valuation.map_sub v _ _).trans
    (max_le (by rw [map_pow,map_mul]; exact pow_le_one₀ zero_le ((mul_le_of_le_one_right' ht).trans hw))
      (by rw [map_pow]; exact pow_le_one₀ zero_le hw))

/-- The pure p-power critical orbit is a unit: every nonconstant
variation from 1 is divisible by 37 in valuation. -/
theorem identity_orbit_valuation (r : ℕ) (hr : 2≤r) (η : E) (hη : η^(37^r) = 1) :
    v (normalizedTargetValue 37 r (9*37^r) η) = 1 := by
  have hηv : v η=1 := by
    have hh := congrArg v hη
    rw [map_pow,map_one] at hh
    exact (pow_eq_one_iff_of_nonneg zero_le (by positivity)).mp hh
  have hbase := scalar_valuation r hr (0 : Fin 9)
  rw [root0,map_one,ite_eq_right (by decide : (0 : Fin 9) ≠ 6)] at hbase
  let N := 9*37^r
  let a : E := normalizedTargetValue 37 r N 1
  let b := normalizedTargetValue 37 r N η-a
  have hp : v b≤v P := by
    have hs := scaled_criticalDiff_layers 37 9 0 0 r (by decide) (1:E) η hη
    simp only [Nat.zero_add] at hs
    have hd : b = P^r*criticalDiff N 1 η := by
      unfold b a normalizedTargetValue
      rw [← mul_sub,← one_mul η,target_eval_difference,one_mul]
    rw [hd,hs]
    apply Valuation.map_sum_le v
    intro j hj
    have hj' := mem_range.mp hj
    rw [map_mul,map_pow]
    have hi : v (unitDiff 37 (9*37^(r-j)) ((1:E)^(37^j)) (η^(37^j))) ≤ 1 := by
      apply unit_diff_le_one
      · simp
      · simp [hηv]
    apply (mul_le_of_le_one_right' hi).trans
    simpa only [pow_one] using (pow_le_pow_of_le_one zero_le vp_lt_one.le (by omega : 1≤r-j))
  have he : normalizedTargetValue 37 r N η = a+b := by unfold a b; ring
  rw [he,Valuation.map_add_eq_of_lt_left v (hp.trans_lt (by simpa [a,N,hbase] using vp_lt_one))]
  exact hbase

/-- Every critical point in a split ninth-root fiber has the same
valuation as its base scalar. The entire exceptional fiber has
valuation of 37, all other fibers are units. -/
theorem fiber_valuation (r : ℕ) (hr : 2≤r) (i : Fin 9) (η : E) (hη : η^(37^r)=1) :
    v (normalizedTargetValue 37 r (9*37^r) (intToAlgCl 37 (root i)*η)) =
      if i=6 then v P else 1 := by
  by_cases hi : i=0
  · subst i
    rw [root0,map_one,one_mul,ite_eq_right (by decide : (0 : Fin 9) ≠ 6)]
    exact identity_orbit_valuation r hr η hη
  by_cases hη1 : η=1
  · subst η
    rw [mul_one,scalar_valuation r hr i]
  have hoo := orderOf_dvd_of_pow_eq_one hη
  obtain ⟨s,hs,hos⟩ := (Nat.dvd_prime_pow (by decide : (37:ℕ).Prime)).mp hoo
  have hs0 : 0<s := by
    by_contra! hn
    have h : s=0 := by omega
    rw [h,pow_zero] at hos
    exact hη1 (orderOf_eq_one_iff.mp hos)
  let h := s-1
  let d := r-s
  have hsh : h+1=s := by dsimp [h]; omega
  have hrd : d+(h+1)=r := by dsimp [d]; omega
  have hprim : IsPrimitiveRoot η (37^(h+1)) := by
    rw [hsh,← hos]
    exact IsPrimitiveRoot.orderOf _
  have hred0 : PadicInt.toZMod (root i) ≠ 0 := by rw [root_red]; exact finite_root_residue i
  have hred1 : PadicInt.toZMod (root i) ≠ 1 := by
    intro he
    apply hi
    apply root_table_distinct
    change (lifts i : ZMod 37) = (lifts 0 : ZMod 37)
    rw [← root_red,he]
    decide +kernel
  obtain ⟨k,hk1,hk3,hkp,hvd,hidx,hmax⟩ :=
    valuation_split_padic_difference 37 (by decide) 9 0 d h (root i) η (root_pow i)
      hred0 hred1 (by decide) hprim
  rw [Nat.zero_add,hrd,scalar_valuation r hr i] at hmax
  rw [hmax,max_eq_left]
  have hηv : v η=1 := by
    have hh := congrArg v hη
    rw [map_pow,map_one] at hh
    exact (pow_eq_one_iff_of_nonneg zero_le (by positivity)).mp hh
  have hδ : v (η^(37^h)-1) ≤ 1 := by
    exact (Valuation.map_sub v _ _).trans (by rw [map_pow,hηv,one_pow,map_one,max_self])
  have hl : v P^(0+2*d+2)*v (η^(37^h)-1)^k ≤ v P := by
    apply (mul_le_of_le_one_right' (pow_le_one₀ zero_le hδ)).trans
    simpa only [pow_one] using pow_le_pow_of_le_one zero_le vp_lt_one.le
      (by omega : 1≤0+2*d+2)
  split
  · exact hl
  · exact hl.trans vp_lt_one.le

end Yamamura.Research.P37TowerRootValues
