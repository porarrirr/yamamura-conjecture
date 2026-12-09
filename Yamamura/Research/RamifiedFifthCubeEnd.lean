module

public import Yamamura.Research.RamifiedFiberDepthTwo
public import Yamamura.Research.RamifiedCubeComplement
public import Yamamura.Research.ElevenFifthCubeEnd
import all Yamamura.Research.RamifiedFiberTransfer
import all Yamamura.Research.RamifiedShallowSquareClass
import all Yamamura.Research.ElevenFifthLinearCubeEnd
import all Yamamura.Research.ElevenFifthCubeEnd
import all Yamamura.Research.ElevenFullQuarter
import all Yamamura.Research.BandResultantIntegration
import all Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.DiscriminantObstructions
import Mathlib.Tactic

public noncomputable section

namespace Yamamura.Research.RamifiedFifthCubeEnd

open Polynomial Finset
open scoped NNReal Classical
open PAdicBandReduction RamifiedFiberTransfer RamifiedActualFiberDiscr RamifiedFiberDepthTwo
open ElevenFifthLinearCubeEnd ElevenFifthSingularDigits ElevenFifthCubeUnit ElevenFifthCubeEnd
open RamifiedCubeComplement CubeNormArithmetic ElevenFullQuarter BandResultantCompression

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local notation "E" => PadicAlgCl 11
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => (11 : E)

private theorem fifth_shape (e n : ℕ) (he : 1≤e)
    (hlo : 5*11^e≤n) (hhi : n<6*11^e) :
    ∃ c : ZMod 11, c≠0 ∧
      (clearedTruncatedLog n).map (Int.castRingHom (ZMod 11)) =
        (C c * (X*((X-C 4)^2*cubePoly (ZMod 11))))^(11^e) := by
  have hq : 0<11^e := by positivity
  have hband : n/11^e=5 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).2 hhi)
    · exact (Nat.le_div_iff_mul_le hq).2 hlo
  have hhi' : n<11^(e+1) := by rw [pow_succ']; omega
  obtain ⟨c,hc,hF⟩ := cleared_shape (p:=11) (e:=e) (n:=n)
    (by decide) he (by omega) hhi'
  rw [hband,fifth_factor,cubeFactor_eq] at hF
  exact ⟨c,hc,hF⟩

private theorem eval_one_unit (e n : ℕ) (he : 1≤e)
    (hlo : 5*11^e≤n) (hhi : n<6*11^e) : v (cleval n (1:E))=1 := by
  obtain ⟨c,hc,hF⟩ := fifth_shape e n he hlo hhi
  let F := clearedTruncatedLog n
  have hFZ : ((F.eval 1 : ℤ) : ZMod 11)≠0 := by
    have hh := congrArg (fun f : (ZMod 11)[X] => f.eval 1) hF
    change ((F.map (Int.castRingHom (ZMod 11))).eval 1)=_ at hh
    have hnum : ((1 : ZMod 11)-4)^2 * ((1 : ZMod 11)^2+1+1)=5 := by decide
    simp only [eval_pow,eval_mul,eval_C,eval_X,eval_sub,cubePoly,eval_add,eval_one,
      one_mul,hnum] at hh
    have heq : ((F.map (Int.castRingHom (ZMod 11))).eval 1)=((F.eval 1 : ℤ) : ZMod 11) := by
      rw [eval_map]
      simpa only [map_one,Int.coe_castRingHom] using (eval₂_at_apply (p:=F) (Int.castRingHom (ZMod 11)) (1:ℤ))
    rw [← heq,hh]
    exact pow_ne_zero _ (mul_ne_zero hc (by decide))
  have hE : cleval n (1:E)=((F.eval 1 : ℤ):E) := by
    unfold cleval
    rw [eval_map]
    simpa only [map_one,Int.coe_castRingHom] using (eval₂_at_apply (p:=F) (Int.castRingHom E) (1:ℤ))
  rw [hE]
  exact int_unit_valuation hFZ

private theorem eval_cube_small (e n : ℕ) (he : 1≤e)
    (hlo : 5*11^e≤n) (hhi : n<6*11^e) (z : E)
    (hz : z^2+z+1=0) (hzu : v z≤1) : v (cleval n z)≤v P := by
  obtain ⟨c,_,hF⟩ := fifth_shape e n he hlo hhi
  let F := clearedTruncatedLog n
  let D := cubePoly ℤ
  obtain ⟨hd,hm⟩ := cube_degree_monic ℤ
  have hF2 : 2≤F.natDegree := by
    have hp : 11≤11^e := by simpa using (Nat.pow_le_pow_right (by decide : 0<(11:ℕ)) he)
    have hFn : F.natDegree=n := by
      rw [← Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective),
        clearedTruncatedLog_map_rat,natDegree_C_mul,truncatedLog_natDegree (by omega)]
      exact_mod_cast (PAdicBandReduction.lcmRange_pos n).ne'
    omega
  obtain ⟨a,b,hr,_⟩ := resultant_cube_as_norm_with_rem F hF2
  have hmod := congrArg (Polynomial.map (Int.castRingHom (ZMod 11))) hr
  have hD : (cubePoly ℤ).map (Int.castRingHom (ZMod 11))=cubePoly (ZMod 11) := by
    simp [cubePoly,Polynomial.map_add,Polynomial.map_pow]
  rw [map_modByMonic _ hm,hD,hF] at hmod
  have hdiv : cubePoly (ZMod 11)∣(C c * (X*((X-C 4)^2*cubePoly (ZMod 11))))^(11^e) := by
    apply dvd_pow _ (by positivity : 11^e≠0)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  rw [(modByMonic_eq_zero_iff_dvd (cube_degree_monic (ZMod 11)).2).2 hdiv,
    Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,Polynomial.map_C] at hmod
  have ha : (a:ZMod 11)=0 := by
    have hh := congrArg (fun X : (ZMod 11)[X] => X.coeff 0) hmod
    simpa only [Polynomial.coeff_zero,coeff_add,coeff_C_mul,coeff_C_zero,coeff_X_zero,mul_zero,add_zero,
      Int.coe_castRingHom] using hh.symm
  have hb : (b:ZMod 11)=0 := by
    have hh := congrArg (fun X : (ZMod 11)[X] => X.coeff 1) hmod
    simpa only [Polynomial.coeff_zero,coeff_add,coeff_C_mul,coeff_C_of_ne_zero Nat.one_ne_zero,coeff_X_one,
      zero_add,mul_one,Int.coe_castRingHom] using hh.symm
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 11).1 ha
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 11).1 hb
  let g (f : ℤ[X]) := (f.map (Int.castRingHom E)).eval z
  have h := congrArg g (modByMonic_add_div F D)
  have hG : g D=0 := by
    simp only [g,D,cubePoly,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,
      eval_add,eval_pow,eval_X,eval_one]
    exact hz
  have hcalc : cleval n z=(a:E)+(b:E)*z := by
    have hh : g (F %ₘ D)+g D*g (F/ₘ D)=g F := by
      simpa only [g,Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul] using h
    rw [hG,zero_mul,add_zero,hr] at hh
    simpa only [g,cleval,F,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,
      Polynomial.map_C,eval_add,eval_C,eval_mul,eval_X,Int.coe_castRingHom] using hh.symm
  have hval (k : ℤ) : v (k:E)≤1 := by
    rw [← map_intCast (algebraMap ℚ_[11] E)]
    exact NNReal.coe_le_coe.mp (by rw [PadicAlgCl.valuation_coe,PadicAlgCl.norm_extends]; exact Padic.norm_int_le_one _)
  rw [hcalc,hu,hw,Int.cast_mul,Int.cast_mul,Int.cast_natCast]
  rw [mul_assoc,← mul_add]
  rw [map_mul]
  apply mul_le_of_le_one_right'
  apply (Valuation.map_add v _ _).trans
  apply max_le (hval _)
  rw [map_mul]
  exact (mul_le_of_le_one_right' hzu).trans (hval _)

private theorem tame_resultant_factor (n r : ℕ) (_hn : 0<n) (hr : 0<r) :
    sourceResultant n (3*r) =
      ((cubePoly ℤ).resultant (clearedTruncatedLog n) 2 (clearedTruncatedLog n).natDegree) *
        ((cubeComp ℤ r).resultant (clearedTruncatedLog n) (cubeComp ℤ r).natDegree
          (clearedTruncatedLog n).natDegree) := by
  let F := clearedTruncatedLog n
  let D := cubePoly ℤ
  let J := cubeComp ℤ r
  have hG : P37CriticalGeometry.geom ℤ (3*r)=D*J := cube_factorization ℤ r
  have hh : (P37CriticalGeometry.geom ℤ (3*r)).natDegree=3*r-1 := geomSum_natDegree (by omega)
  have hJmon : J.Monic :=
    (cube_degree_monic ℤ).2.of_mul_monic_left (hG ▸ monic_geom_sum_X (show 3*r≠0 by omega))
  have hDims : D.natDegree+J.natDegree=3*r-1 := by
    rw [hG,natDegree_mul (cube_degree_monic ℤ).2.ne_zero hJmon.ne_zero] at hh
    exact hh
  unfold sourceResultant
  rw [hG,← hDims,resultant_mul_left _ _ _ _ le_rfl,(cube_degree_monic ℤ).1]

/-- Actual ramified fifth-band endpoint when only the cube pair is
singular and its normalized unit is nonsquare. -/
theorem discr_nonsquare_fifth_ramified_cube (s e a r : ℕ)
    (he : 2≤e) (ha : 1≤a) (hat : a+1≤e)
    (hs : s%2=1) (hn : s^2=3*r*11^a)
    (hr : 3≤r) (hrOdd : r%2=1) (hr5 : r%5≠0) (hr11 : r%11≠0)
    (hlo : 5*11^e≤s^2) (hhi : s^2<6*11^e)
    (b : Fin 11) (hb : 55+b.val=s^2/11^(e-1))
    (hneg : b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 ∨
          b.val=5 ∨ b.val=6 ∨ b.val=9 ∨ b.val=10) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  let n := s^2
  let m := 3*r
  let F := clearedTruncatedLog n
  let u := PAdicBandReduction.lcmRange n/11^e
  let T := (cubeComp ℤ r).resultant F (cubeComp ℤ r).natDegree F.natDegree
  have hq : 0<11^e := by positivity
  have hpos : 0<n := by omega
  have hr11' : (r:ZMod 11)≠0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  have hm11 : ¬11∣m := by
    intro h
    have h0 := (ZMod.natCast_eq_zero_iff m 11).2 h
    change ((3*r : ℕ):ZMod 11)=0 at h0
    rw [Nat.cast_mul] at h0
    exact (mul_ne_zero (by decide : (↑(3:ℕ):ZMod 11)≠0) hr11') h0
  have hu : (u:ZMod 11)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact prime_not_dvd_lcmRange_div_pow (by decide) (by omega) (by rw [pow_succ']; omega)
  obtain ⟨W,hW,hWr⟩ := cube_resultant_divided e n (by omega) hlo hhi b hb
  rw [show decide (e=1)=false by simp [show e≠1 by omega]] at hWr
  obtain ⟨hT0,hT⟩ := tame_complement_is_square_unit e r n (by omega) hr11' hr hrOdd hr5 hlo hhi
  change (T:ZMod 11)≠0 at hT0
  change IsSquare (T:ZMod 11) at hT
  have hsrc : sourceResultant n m=11^2*(W*T) := by
    rw [tame_resultant_factor n r hpos (by omega),hW]
    change (11^2*W)*T=_
    ring
  have hunit : ¬ IsSquare ((W*T:ℤ):ZMod 11) := by
    obtain ⟨w,hw⟩ := hT
    have hw0 : w≠0 := by intro h; rw [hw,h,zero_mul] at hT0; exact hT0 rfl
    intro hSq
    obtain ⟨x,hx⟩ := hSq
    rw [Int.cast_mul,hWr,hw] at hx
    let d := (u:ZMod 11)*w
    have hd : d≠0 := mul_ne_zero hu hw0
    apply table_nonsquare b hneg (x/d)
    field_simp [hd]
    dsimp [d]
    linear_combination hx
  have hU : ¬ IsSquare (sourceResultant n m : ℚ_[11]) := by
    intro h
    rw [hsrc,Int.cast_mul,Int.cast_pow] at h
    have hsq := h.div (show IsSquare (((11:ℤ):ℚ_[11])^2) from ⟨11,by norm_num [pow_two]⟩)
    apply padic_int_nonsquare_of_residue (W*T) hunit
    rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : ((11:ℤ):ℚ_[11])≠0))] at hsq
  have hval : v (sourceResultant n m : E)=(v P)^2 := by
    have h0 : ((W*T : ℤ):ZMod 11)≠0 := fun hh => hunit (hh ▸ ⟨0,by simp⟩)
    rw [hsrc,Int.cast_mul,Int.cast_pow,map_mul,map_pow,int_unit_valuation h0,mul_one]
    rfl
  have h1 := eval_one_unit e n (by omega) hlo hhi
  let _ : NeZero ((3:ℕ):E) := ⟨by norm_num⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E 3
  have hz' : IsPrimitiveRoot (z^2) 3 := hz.pow_of_coprime 2 (by decide)
  have hneq {x : E} (hx : IsPrimitiveRoot x 3) : x≠1 := by
    intro h
    have hi := hx.pow_inj (i:=0) (j:=1) (by decide) (by decide) (by simp [h])
    omega
  have hzm {x : E} (hx : IsPrimitiveRoot x 3) : x^m=1 := by
    change x^(3*r)=1
    rw [pow_mul,hx.pow_eq_one,one_pow]
  have hsmall {x : E} (hx : IsPrimitiveRoot x 3) : v (cleval n x)≤v P := by
    have hpoly : (x^2+x+1)*(x-1)=0 := by linear_combination hx.pow_eq_one
    have hpol := (mul_eq_zero.mp hpoly).resolve_right (sub_ne_zero.mpr (hneq hx))
    apply eval_cube_small e n (by omega) hlo hhi x hpol
    exact (RamifiedShallowSquareClass.root_v_one (by decide) hx.pow_eq_one).le
  have htw : z≠z^2 := by
    intro h
    have h0 := hz.pow_inj (i:=1) (j:=2) (by decide) (by decide) (by simpa using h)
    omega
  have hDepth := shallow_of_two_roots n m (by dsimp [m]; omega) h1 z (z^2) (hzm hz) (hzm hz')
    (hneq hz) (hneq hz') htw (hsmall hz) (hsmall hz') hval
  exact discr_nonsquare_of_tame_fiber s m a e 2 (by dsimp [m]; omega) (by decide) hm11 ha hs hn
    (by omega) (by omega) hDepth hU

theorem hard_example_10131 :
    6*2^26≤4*(10131:ℕ)^2 ∧ 4*(10131:ℕ)^2<7*2^26 ∧
      ¬ IsSquare (Yamamura.truncatedLog (10131^2)).discr := by
  refine ⟨by decide,by decide,?_⟩
  exact discr_nonsquare_fifth_ramified_cube 10131 7 2 282747
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ⟨2,by decide⟩
    (by decide) (by decide)

end Yamamura.Research.RamifiedFifthCubeEnd
