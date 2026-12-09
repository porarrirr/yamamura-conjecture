module

public import Yamamura.Research.RamifiedFifthCubeEnd
import all Yamamura.Research.RamifiedFifthCubeEnd
import all Yamamura.Research.RamifiedFiberDepthTwo
import all Yamamura.Research.RamifiedFiberTransfer
import all Yamamura.Research.RamifiedShallowSquareClass
import all Yamamura.Research.ElevenFifthLinearEnd
import all Yamamura.Research.ElevenFifthLinearCubeEnd
import all Yamamura.Research.ElevenFullQuarter
import all Yamamura.Research.BandResultantIntegration
import all Yamamura.Research.DiscriminantObstructions
import Mathlib.Tactic

public noncomputable section

namespace Yamamura.Research.RamifiedFifthSplitEnd

open Polynomial Finset
open scoped NNReal Classical
open ElevenFifthLinearEnd ElevenFifthLinearCubeEnd ElevenFifthSingularDigits
open PrimeSquareModularValuation PrimeSquareModularResultant BandResultantCompression ElevenFullQuarter
open CubeNormArithmetic PAdicBandReduction RamifiedFiberTransfer RamifiedActualFiberDiscr RamifiedFiberDepthTwo
open RamifiedFifthCubeEnd RamifiedShallowSquareClass

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local notation "E" => PadicAlgCl 11
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((11:ℕ):E)

/-- Actual degree n supplies the coefficients; tame degree m supplies
the geometric factor. On the split-only branch its resultant has
exactly one factor of 11. -/
theorem tame_split_valuation_one (e n m : ℕ) (he : 1≤e)
    (hm : 0<m) (hm0 : (m:ZMod 11)≠0) (hm3 : m%3=1) (h5 : 5∣m)
    (hlo : 5*11^e≤n) (hhi : n<6*11^e) :
    (sourceResultant n m).natAbs.factorization 11=1 := by
  let F := clearedTruncatedLog n
  let G := geom ℤ (m-1)
  let F2 := F.map (Int.castRingHom (ZMod 121))
  let G2 := G.map (Int.castRingHom (ZMod 121))
  let G1 := geom (ZMod 11) (m-1)
  let F1 := F.map (Int.castRingHom (ZMod 11))
  let Q := G2 /ₘ (X-C 81)
  let Q1 := Q.map (reduce 11)
  have hq : 0<11^e := by positivity
  have hband : n/11^e=5 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).2 hhi)
    · exact (Nat.le_div_iff_mul_le hq).2 hlo
  have hGm : G.Monic := by
    rw [Monic,leadingCoeff,geom_natDegree]
    exact geom_coeff_top _
  have H0 : G2.eval 81=0 := by
    change ((geom ℤ (m-1)).map (Int.castRingHom (ZMod 121))).eval 81=0
    rw [geom_map]
    exact geom_root81 m hm h5
  have hF12 : n<11^(e+1) := by
    rw [pow_succ (11:ℕ) e,Nat.mul_comm (11^e) 11]
    exact lt_trans hhi (Nat.mul_lt_mul_of_pos_right (by decide : 6<11) hq)
  have hFsl : 11^e≤n := by omega
  have H1 : reduce 11 (F2.eval 81)=0 ∧ F2.eval 81≠0 := eval_status e n he hlo hhi
  have hred81 : reduce 11 (81 : ZMod 121)=4 := by
    rw [show (81 : ZMod 121)=((81:ℕ):ZMod 121) from rfl,map_natCast]
    decide
  have hGred : G2.map (reduce 11)=G1 := by
    change ((geom ℤ (m-1)).map (Int.castRingHom (ZMod 121))).map (reduce 11) = _
    rw [geom_map]
    exact geom_map (reduce 11) (m-1)
  have hFred : F2.map (reduce 11)=F1 := by
    change (F.map (Int.castRingHom (ZMod 121))).map (reduce 11)=_
    rw [Polynomial.map_map]
    congr 1
    ext z
    simp
  have hQred : Q1=G1 /ₘ (X-C 4) := by
    change (G2 /ₘ (X-C 81)).map (reduce 11)=_
    rw [map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub,map_X,map_C,hred81,hGred]
  have hGfac : G1=(X-C 4)*Q1 := by
    have hh := modByMonic_add_div G2 (X-C (81:ZMod 121))
    rw [modByMonic_X_sub_C_eq_C_eval,H0,C_0,zero_add] at hh
    have hh' := congrArg (Polynomial.map (reduce 11)) hh
    simpa only [Q,Q1,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,hGred,hred81] using hh'.symm
  have hQX : IsCoprime Q1 X := by
    have h := geom_coprime_X m
    change IsCoprime G1 X at h
    rw [hGfac] at h
    exact h.of_mul_left_right
  have hQC : IsCoprime Q1 cubeFactor := by
    have h := geom_coprime_cube m hm hm3
    change IsCoprime G1 cubeFactor at h
    rw [hGfac] at h
    exact h.of_mul_left_right
  have hGfour : G1.eval 4=0 := by rw [hGfac]; simp
  have hQA : IsCoprime Q1 (X-C 4) := by
    rw [hQred]
    exact (isCoprime_of_is_root_of_eval_derivative_ne_zero G1 4
      (geom_deriv_four m hm hm0 hGfour)).symm
  have hcop : IsCoprime Q1 F1 := by
    obtain ⟨c,hc,hh⟩ := cleared_shape (p:=11) (e:=e) (n:=n) (by decide) he hFsl hF12
    change F1 = _ at hh
    rw [hband,fifth_factor] at hh
    have hc' : IsCoprime Q1 (C c) := by
      refine ⟨0,C c⁻¹,?_⟩
      rw [zero_mul,zero_add,← C_mul,inv_mul_cancel₀ hc,C_1]
    rw [hh]
    exact (hc'.mul_right (hQX.mul_right (hQA.pow_right.mul_right hQC))).pow_right
  have Hn := exact_one_of_linear_lift_coprime (p:=11) G F hGm 81 1
      (by decide) H0 H1.1 H1.2 (by
        change IsCoprime Q1 (F2.map (reduce 11))
        rw [hFred]
        exact hcop)
  rw [one_mul,show G.natDegree=m-1 from geom_natDegree _] at Hn
  have hGeom : P37CriticalGeometry.geom ℤ m=G := by
    simp only [P37CriticalGeometry.geom,G,geom,Nat.sub_add_cancel (show 1≤m by omega)]
  unfold sourceResultant
  rw [hGeom]
  exact Hn

/-- The split lift still contributes exact valuation one to the
tame cofactor after removing the two cube roots. -/
theorem tame_split_complement_valuation_one (e n r : ℕ) (he : 1≤e)
    (hr : 0<r) (hm0 : (r:ZMod 11)≠0) (hr5 : 5∣r)
    (hlo : 5*11^e≤n) (hhi : n<6*11^e) :
    let J := cubeComp ℤ r
    let F := clearedTruncatedLog n
    (J.resultant F J.natDegree F.natDegree).natAbs.factorization 11=1 := by
  dsimp only
  let m := 3*r
  have hnm : 3*r=m := rfl
  have hm : 0<m := Nat.mul_pos (by decide) hr
  have hn5 : 5∣m := dvd_mul_of_dvd_right hr5 _
  let F := PAdicBandReduction.clearedTruncatedLog n
  let D := cubePoly ℤ
  let J := cubeComp ℤ r
  let G1 := geom (ZMod 11) (m-1)
  let F1 := F.map (Int.castRingHom (ZMod 11))
  let F2 := F.map (Int.castRingHom (ZMod 121))
  let J2 := J.map (Int.castRingHom (ZMod 121))
  let J1 := cubeComp (ZMod 11) r
  let Q2 := J2 /ₘ (X-C 81)
  let Q1 := Q2.map (reduce 11)
  have hq : 0<11^e := by positivity
  have hq11 : 11≤11^e := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<(11:ℕ)) he)
  have hn : 0<m := by omega
  have hn12 : 12≤m := by omega
  have hband : n/11^e=5 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).2 hhi)
    · exact (Nat.le_div_iff_mul_le hq).2 hlo
  have hn0 : (m : ZMod 11)≠0 := by
    rw [← hnm,Nat.cast_mul]
    exact mul_ne_zero (by decide) hm0
  have hDm := (cube_degree_monic ℤ).2
  have hGeo : geomSum (R:=ℤ) m=D*J := by
    rw [← hnm]
    exact cube_factorization ℤ r
  have hGeoDegree : (geomSum (R:=ℤ) m).natDegree=m-1 := geomSum_natDegree hn
  have hJm : J.Monic := by
    have h : (geomSum (R:=ℤ) m).Monic := by
      have hsum : geomSum (R:=ℤ) m=geom ℤ (m-1) := by
        unfold geomSum geom
        rw [Nat.sub_add_cancel (show 1≤m by omega)]
      rw [hsum,Monic,leadingCoeff,geom_natDegree]
      exact geom_coeff_top _
    rw [hGeo] at h
    exact hDm.of_mul_monic_left h
  have hGeo1 : G1=cubeFactor*J1 := by
    have hg : G1=geomSum (R:=ZMod 11) m := by
      dsimp [G1,geom,geomSum]
      rw [Nat.sub_add_cancel (show 1≤m by omega)]
    rw [hg,← hnm,cubeFactor_eq]
    exact cube_factorization (ZMod 11) r
  have hGeo2 : geom (ZMod 121) (m-1)=cubePoly (ZMod 121)*J2 := by
    have h := congrArg (Polynomial.map (Int.castRingHom (ZMod 121))) hGeo
    rw [geomSum_map,Polynomial.map_mul,cubeComp_map] at h
    change geomSum (R:=ZMod 121) m=(D.map _)*cubeComp (ZMod 121) r at h
    have hD : D.map (Int.castRingHom (ZMod 121))=cubePoly (ZMod 121) := by
      simp [D,cubePoly,Polynomial.map_add,Polynomial.map_pow]
    rw [hD] at h
    simpa [geom,geomSum, J2,J,cubeComp_map,Nat.sub_add_cancel (show 1≤m by omega)] using h
  have hroot : J2.eval 81=0 := by
    have h := geom_root81 m hn hn5
    rw [hGeo2,eval_mul] at h
    have hU : IsUnit ((cubePoly (ZMod 121)).eval 81) := by
      apply unit_of_reduce_ne_zero (p:=11)
      simp [cubePoly, eval_X,eval_one,eval_pow,eval_add,map_ofNat,show (81 : ZMod 11)=4 by decide]
      decide
    exact hU.mul_right_eq_zero.mp h
  have hFred : F2.map (reduce 11)=F1 := by
    change (F.map (Int.castRingHom (ZMod 121))).map (reduce 11)=_
    rw [Polynomial.map_map]
    congr 1
    ext z
    simp
  have hJred : J2.map (reduce 11)=J1 := by
    change ((cubeComp ℤ r).map (Int.castRingHom (ZMod 121))).map (reduce 11)=_
    rw [cubeComp_map]
    exact cubeComp_map (reduce 11) r
  have hred81 : reduce 11 (81 : ZMod 121)=4 := by
    rw [show (81 : ZMod 121)=((81:ℕ):ZMod 121) from rfl,map_natCast]
    decide
  have hQred : Q1=J1 /ₘ (X-C 4) := by
    change (J2 /ₘ (X-C 81)).map (reduce 11)=_
    rw [map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub,map_X,map_C,hred81,hJred]
  have hJfac : J1=(X-C 4)*Q1 := by
    have hh := modByMonic_add_div J2 (X-C (81:ZMod 121))
    rw [modByMonic_X_sub_C_eq_C_eval,hroot,C_0,zero_add] at hh
    have hh' := congrArg (Polynomial.map (reduce 11)) hh
    simpa only [Q2,Q1,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,hJred,hred81] using hh'.symm
  have hQX : IsCoprime Q1 X := by
    have h := geom_coprime_X m
    change IsCoprime G1 X at h
    rw [hGeo1,hJfac] at h
    exact h.of_mul_left_right.of_mul_left_right
  have hQC : IsCoprime Q1 cubeFactor := by
    have h := cubeComp_coprime r hm0
    change IsCoprime J1 cubeFactor at h
    rw [hJfac] at h
    exact h.of_mul_left_right
  have hJfour : J1.eval 4=0 := by rw [hJfac]; simp
  have hGfour : G1.eval 4=0 := by rw [hGeo1,eval_mul,hJfour,mul_zero]
  have hJder : J1.derivative.eval 4≠0 := by
    intro hz
    apply geom_deriv_four m hn hn0 hGfour
    change G1.derivative.eval 4=0
    rw [hGeo1,derivative_mul,eval_add,eval_mul,eval_mul,hz,hJfour,mul_zero,mul_zero,add_zero]
  have hQA : IsCoprime Q1 (X-C 4) := by
    rw [hQred]
    exact (isCoprime_of_is_root_of_eval_derivative_ne_zero J1 4 hJder).symm
  have hF12 : n<11^(e+1) := by
    rw [pow_succ (11:ℕ) e,Nat.mul_comm (11^e) 11]
    exact lt_trans hhi (Nat.mul_lt_mul_of_pos_right (by decide : 6<11) hq)
  have hFsl : 11^e≤n := by omega
  have hcop : IsCoprime Q1 F1 := by
    obtain ⟨c,hc,hh⟩ := cleared_shape (p:=11) (e:=e) (n:=n) (by decide) he hFsl hF12
    change F1 = _ at hh
    rw [hband,fifth_factor] at hh
    have hc' : IsCoprime Q1 (C c) := by
      refine ⟨0,C c⁻¹,?_⟩
      rw [zero_mul,zero_add,← C_mul,inv_mul_cancel₀ hc,C_1]
    rw [hh]
    exact (hc'.mul_right (hQX.mul_right (hQA.pow_right.mul_right hQC))).pow_right
  have hsEval := eval_status e n he hlo hhi
  change reduce 11 (F2.eval 81)=0 ∧ F2.eval 81≠0 at hsEval
  have hA :=
    exact_one_of_linear_lift_coprime (p:=11) J F hJm 81 1
      (by decide) hroot hsEval.1 hsEval.2 (by
        change IsCoprime Q1 (F2.map (reduce 11))
        rw [hFred]
        exact hcop)
  simpa only [one_mul] using hA

private theorem valuation_eq_factorization (U : ℤ) :
    (U : ℚ_[11]).valuation=(U.natAbs.factorization 11 : ℤ) := by
  rw [Padic.valuation_intCast,padicValInt,Nat.factorization_def _ (by decide : Nat.Prime 11)]

private theorem int_valuation_one (U : ℤ) (hU : U.natAbs.factorization 11=1) :
    v (U:E)=v P := by
  have hn : U≠0 := by intro h; simp [h] at hU
  have hnQ : (U:ℚ_[11])≠0 := Int.cast_ne_zero.mpr hn
  have hNorm : ‖(U:ℚ_[11])‖=‖(11:ℚ_[11])‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hnQ,valuation_eq_factorization,hU,
      Padic.norm_eq_zpow_neg_valuation (by norm_num : (11:ℚ_[11])≠0)]
    simp only [Nat.cast_one]
    rw [show (11:ℚ_[11])=((11:ℕ):ℚ_[11]) from rfl,Padic.valuation_p]
  apply NNReal.eq
  rw [← map_intCast (algebraMap ℚ_[11] E),← map_natCast (algebraMap ℚ_[11] E),
    PadicAlgCl.valuation_coe,PadicAlgCl.valuation_coe,PadicAlgCl.norm_extends,PadicAlgCl.norm_extends]
  exact hNorm

private theorem int_nonsquare_of_odd_valuation (U : ℤ) (hU : Odd (U.natAbs.factorization 11)) :
    ¬ IsSquare (U:ℚ_[11]) := by
  intro h
  obtain ⟨x,hx⟩ := h
  have hval := congrArg Padic.valuation hx
  rw [valuation_eq_factorization,← pow_two,Padic.valuation_pow] at hval
  obtain ⟨k,hk⟩ := hU
  rw [hk] at hval
  push_cast at hval
  omega

theorem shallow_of_tame_valuation_one (n m : ℕ) (hm : 0<m)
    (h0 : v (cleval n (1:E))=1)
    (hr : v (sourceResultant n m : E)=v P) :
    ∀ z : E, z^m=1 → (v P)^2 < v (cleval n z) := by
  intro z hz
  have hSmall : (v P)^2<v P := by
    rw [pow_two]
    exact mul_lt_of_lt_one_right (vp_pos (p:=11)) (vp_lt_one (p:=11))
  by_cases hz1 : z=1
  · rw [hz1,h0]
    exact hSmall.trans (vp_lt_one (p:=11))
  let T := (P37CriticalGeometry.geom E m).roots.toFinset
  let f (z : E) := v (cleval n z)
  have hZ : z∈T := by
    apply Multiset.mem_toFinset.mpr
    exact (mem_roots (P37CriticalGeometry.geom_monic hm).ne_zero).2
      ((P37CriticalGeometry.geom_isRoot_iff hm z).2 ⟨hz,hz1⟩)
  have hf (w : E) (hw : w∈T) : f w≤1 := by
    have hh := (mem_roots (P37CriticalGeometry.geom_monic hm).ne_zero).1 (Multiset.mem_toFinset.mp hw)
    exact cleval_le_one (root_v_one hm.ne' ((P37CriticalGeometry.geom_isRoot_iff hm w).1 hh).1).le
  rw [resultant_eval_cast n m hm,geom_product_finset hm,map_prod,← mul_prod_erase T f hZ] at hr
  have hProd : (∏ x ∈ T.erase z, f x)≤1 := by
    apply prod_le_one
    intro w hw
    exact hf w (mem_of_mem_erase hw)
  exact hSmall.trans_le (hr ▸ mul_le_of_le_one_right' hProd)

theorem discr_nonsquare_fifth_ramified_split_only (s e a m : ℕ)
    (he : 1≤e) (ha : 1≤a) (hat : a+1≤e) (hs : s%2=1)
    (hn : s^2=m*11^a) (hm : 0<m) (hm3 : m%3=1) (hm5 : 5∣m)
    (hm11 : m%11≠0) (hlo : 5*11^e≤s^2) (hhi : s^2<6*11^e) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  have hm0 : (m:ZMod 11)≠0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  have hf := tame_split_valuation_one e (s^2) m he hm hm0 hm3 hm5 hlo hhi
  have hv := int_valuation_one _ hf
  have hU := int_nonsquare_of_odd_valuation (sourceResultant (s^2) m) (by rw [hf]; decide)
  have hD := shallow_of_tame_valuation_one (s^2) m hm (eval_one_unit e (s^2) he hlo hhi) hv
  exact discr_nonsquare_of_tame_fiber s m a e 2 hm (by decide)
    (by rwa [Nat.dvd_iff_mod_eq_zero]) ha hs hn (by omega) (by omega) hD hU

theorem hard_example_10175 :
    6*2^26≤4*(10175:ℕ)^2 ∧ 4*(10175:ℕ)^2<7*2^26 ∧
      ¬ IsSquare (Yamamura.truncatedLog (10175^2)).discr := by
  refine ⟨by decide,by decide,?_⟩
  exact discr_nonsquare_fifth_ramified_split_only 10175 7 2 (925^2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Yamamura.Research.RamifiedFifthSplitEnd
