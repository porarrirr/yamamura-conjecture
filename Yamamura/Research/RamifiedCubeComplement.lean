module

public import Yamamura.Research.ElevenFifthLinearCubeEnd
import all Yamamura.Research.ElevenFifthLinearCubeEnd
import all Yamamura.Research.ElevenFullQuarter
import all Yamamura.Research.BandResultantIntegration
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.RamifiedCubeComplement

open Polynomial Finset
open ElevenFifthLinearCubeEnd CubeNormArithmetic BandResultantCompression ElevenFullQuarter
open PAdicBandReduction

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem cubeComp_remainder (m : ℕ) :
    cubeComp (ZMod 11) m %ₘ cubePoly (ZMod 11) = C (m : ZMod 11) := by
  let H := cubePoly (ZMod 11)
  let f := AdjoinRoot.mk H
  obtain ⟨hd,hm⟩ := cube_degree_monic (ZMod 11)
  have hx : f ((X : (ZMod 11)[X])^3)=1 := by
    have hh : H∣(X : (ZMod 11)[X])^3-1 := ⟨X-1,by unfold H cubePoly; ring⟩
    exact (AdjoinRoot.mk_eq_mk (f:=H)).2 hh |>.trans (map_one _)
  have hv : f (cubeComp (ZMod 11) m)=f (C (m : ZMod 11)) := by
    rw [cubeComp_sum,map_sum]
    simp only [map_pow,hx,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
    rw [map_natCast (C : ZMod 11 →+* (ZMod 11)[X]), map_natCast]
  have hr := congrArg (AdjoinRoot.modByMonicHom hm) hv
  change cubeComp (ZMod 11) m %ₘ H = C (m : ZMod 11) %ₘ H at hr
  have hC : C (m:ZMod 11) %ₘ H = C (m:ZMod 11) := (modByMonic_eq_self_iff hm).2 (by
    apply (degree_C_le : (C (m : ZMod 11)).degree≤0).trans_lt
    rw [degree_eq_natDegree hm.ne_zero,hd]
    decide)
  exact hr.trans hC

private theorem cubeComp_degree (m : ℕ) (hm : 0<m) :
    (cubeComp (ZMod 11) m).natDegree=3*m-3 := by
  have h := cube_factorization (ZMod 11) m
  obtain ⟨hd,hD⟩ := cube_degree_monic (ZMod 11)
  have hJ : cubeComp (ZMod 11) m≠0 := by
    intro hz
    rw [hz,mul_zero] at h
    have hn := geomSum_natDegree (R:=ZMod 11) (n:=3*m) (by omega)
    rw [h,natDegree_zero] at hn
    omega
  have hG := geomSum_natDegree (R:=ZMod 11) (n:=3*m) (by omega)
  rw [h,natDegree_mul hD.ne_zero hJ,hd] at hG
  omega

/-- The complementary resultant after removing the two cube roots has a
nonzero square residue at 11 when there is no order-five critical root. -/
theorem tame_complement_is_square_unit (e m n : ℕ) (he : 1≤e) (hm0 : (m : ZMod 11)≠0)
    (hm : 3≤m) (hodd : m%2=1) (h5 : m%5≠0)
    (hlo : 5*11^e≤n) (hhi : n<6*11^e) :
    let J := cubeComp ℤ m
    let F := clearedTruncatedLog n
    let T := (J.resultant F J.natDegree F.natDegree : ℤ)
    (T : ZMod 11)≠0 ∧ IsSquare (T : ZMod 11) := by
  dsimp only
  let K := ZMod 11
  let f := Int.castRingHom K
  let J := cubeComp K m
  let D := cubePoly K
  let V : K[X] := X-C 4
  let H := (X*V^2)*D
  let F := clearedTruncatedLog n
  let d := 3*m-3
  have hJmap : (cubeComp ℤ m).map f=J := cubeComp_map f m
  have hJ : (cubeComp ℤ m).Monic := by
    have hh : (geomSum (R:=ℤ) (3*m)).Monic := by
      have h : geomSum (R:=ℤ) (3*m)=geom ℤ (3*m-1) := by
        unfold geomSum geom
        rw [Nat.sub_add_cancel (show 1≤3*m by omega)]
      rw [h,Monic,leadingCoeff,geom_natDegree]
      exact geom_coeff_top _
    rw [cube_factorization ℤ m] at hh
    exact (cube_degree_monic ℤ).2.of_mul_monic_left hh
  have hJm : J.Monic := hJmap ▸ hJ.map f
  have hJd : J.natDegree=d := cubeComp_degree m (by omega)
  have hd0 : (cubeComp ℤ m).natDegree=d := by rw [← hJ.natDegree_map f,hJmap,hJd]
  have hq0 : 0<11^e := by positivity
  have hn0 : 0<n := by omega
  have hfdeg : F.natDegree=n := by
    rw [← Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective),
      clearedTruncatedLog_map_rat, natDegree_C_mul,truncatedLog_natDegree hn0]
    exact_mod_cast (lcmRange_pos n).ne'
  obtain ⟨hDd,hDm⟩ := cube_degree_monic K
  have hVm : V.Monic := monic_X_sub_C 4
  have hmH : H.Monic := (monic_X.mul (hVm.pow 2)).mul hDm
  have hdV : V.natDegree=1 := natDegree_X_sub_C _
  have hdA : ((X:K[X])*V^2).natDegree=3 := by
    rw [natDegree_mul X_ne_zero (pow_ne_zero _ hVm.ne_zero),natDegree_pow,natDegree_X,hdV]
  have hdH : H.natDegree=5 := by
    change ((X*V^2)*D).natDegree=5
    rw [natDegree_mul ((monic_X.mul (hVm.pow 2)).ne_zero) hDm.ne_zero,hdA,hDd]
  have hband : n/11^e=5 := by
    have hq : 0<11^e := by positivity
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).2 hhi)
    · exact (Nat.le_div_iff_mul_le hq).2 hlo
  have hhi' : n<11^(e+1) := by
    rw [pow_succ']
    omega
  obtain ⟨c,hc,hF⟩ := cleared_shape (p:=11) (e:=e) (n:=n) (by decide) he
    (by omega) hhi'
  have hH : X*monicBand 11 5=H := by
    rw [fifth_factor,cubeFactor_eq]
    exact (mul_assoc _ _ _).symm
  rw [hband,hH] at hF
  let B := C c * H
  have hB : B.natDegree=5 := by rw [natDegree_C_mul hc,hdH]
  have hB0 : B≠0 := by exact mul_ne_zero (by simpa using hc) hmH.ne_zero
  have hpow : (B^(11^e)).natDegree=5*11^e := by rw [natDegree_pow,hB,Nat.mul_comm]
  have hdEven : Even d := by
    refine ⟨d/2,?_⟩
    dsimp [d]
    omega
  have ht : (((cubeComp ℤ m).resultant F (cubeComp ℤ m).natDegree F.natDegree : ℤ) : K) =
      c^d * H.resultant J 5 d := by
    change f _ = _
    rw [← resultant_map_map,hJmap,hd0,hfdeg,hF]
    change J.resultant (B^(11^e)) d n = _
    rw [resultant_comm,(hdEven.mul_right n).neg_one_pow,one_mul]
    have hh : (B^(11^e)).resultant J n d=B.resultant J B.natDegree d := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 5*11^e≤n from hlo)
      rw [hk,← hpow,resultant_add_left_deg _ _ _ _ _ le_rfl,
        (hdEven.mul_right k).neg_one_pow,show J.coeff d=1 by rw [← hJd]; exact hJm.coeff_natDegree,
        one_pow,one_mul,one_mul,
        resultant_pow_left (f:=B) (g:=J) (11^e) d (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hB0)) hJd.le]
      exact ZMod.pow_card_pow _
    rw [hh,hB,resultant_C_mul_left]
  have hresH : H.resultant J 5 d= (J.eval 4)^2*(m:K)^2 := by
    have hh := resultant_mul_left (X*V^2) D J d hJd.le
    rw [hdA,hDd] at hh
    change H.resultant J 5 d= _ at hh
    rw [hh]
    have hx := resultant_mul_left (X:K[X]) (V^2) J d hJd.le
    rw [natDegree_X,natDegree_pow,hdV] at hx
    change (X*V^2).resultant J 3 d = _ at hx
    rw [hx,resultant_X_sub_C_pow_left _ _ _ _ hJd.le]
    have hx0 : (X:K[X]).resultant J 1 d = 1 := by
      have hz := resultant_X_pow_left J 1 d hJd.le
      rw [pow_one] at hz
      rw [hz,show J.coeff 0=1 by
        have ht : J.eval 0=1 := by
          change (cubeComp K m).eval 0=1
          rw [cubeComp_sum,eval_finsetSum]
          simp only [eval_pow,eval_X,zero_pow (by decide : (3:ℕ)≠0)]
          conv_lhs => rw [show m=(m-1)+1 by omega,geom_sum_succ']
          have hmz : m-1≠0 := by omega
          simp [hmz]
        rwa [← coeff_zero_eq_eval_zero] at ht,one_pow]
    rw [hx0,one_mul]
    have hd2 : 2≤d := by dsimp [d]; omega
    have hrr := resultant_modByMonic_small D J hDm (by rw [hDd,hJd]; exact hd2)
    rw [hDd,hJd,cubeComp_remainder,resultant_C_right,show D.coeff 2=1 by rw [← hDd]; exact hDm.coeff_natDegree,
      one_pow,one_mul] at hrr
    rw [hrr]
  have hJ4 : J.eval 4≠0 := by
    intro hz
    have heq : J.eval 4*((4:K)^3-1)=((4:K)^3)^m-1 := by
      simpa [J,cubeComp_sum,eval_finsetSum,eval_pow,eval_X] using geom_sum_mul ((4:K)^3) m
    rw [hz,zero_mul] at heq
    have hh : ((4:K)^3)^m=1 := by linear_combination -heq
    have hperiod : ((4:K)^3)^5=1 := by decide
    have hred : ((4:K)^3)^m=((4:K)^3)^(m%5) := by
      conv_lhs => rw [← Nat.mod_add_div m 5,pow_add,pow_mul,hperiod,one_pow,mul_one]
    rw [hred] at hh
    have hne : ∀ b : Fin 5, b.val≠0 → ((4:K)^3)^b.val≠1 := by decide +kernel
    exact hne ⟨m%5,Nat.mod_lt _ (by decide)⟩ h5 hh
  rw [ht,hresH]
  obtain ⟨x,hx⟩ := hdEven
  rw [hx,pow_add]
  exact ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hc))
      (mul_ne_zero (pow_ne_zero _ hJ4) (pow_ne_zero _ hm0)), 
    ⟨c^x * (J.eval 4) * (m:K),by ring⟩⟩

end Yamamura.Research.RamifiedCubeComplement
