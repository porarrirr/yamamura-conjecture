module

public import Yamamura.Research.ElevenFifthCubeEval
import all Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.DiscriminantObstructions
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.ElevenFifthCubeUnit

open Polynomial
open ElevenFifthSingularDigits ElevenFifthCubeEval CubeNormArithmetic PAdicBandReduction

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem divide_congruent_coord (x u a : ℤ) (ha : a%11=0)
    (h : (x : ZMod 121)=(u : ZMod 121)*(a : ZMod 121)) :
    ∃ y : ℤ, x=11*y ∧ (y : ZMod 11)=(u : ZMod 11)*(a/11 : ℤ) := by
  have hz : ((x-u*a : ℤ) : ZMod 121)=0 := by push_cast; rw [h,sub_self]
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz
  change x-u*a=121*k at hk
  refine ⟨u*(a/11)+11*k,?_,?_⟩
  · have hh : 11*(a/11)=a := by omega
    have he : 11*(a/11)*u=a*u := by rw [hh]
    linear_combination hk - he
  · push_cast
    rw [show (11:ZMod 11)=0 by decide,zero_mul,add_zero]

/-- Exact division by 11² for the cube norm, carrying its true residue.
No quotient of a resultant modulo 11² is taken. Instead divide both
coordinates and take their integral norm before reduction. -/
theorem cube_resultant_divided (e n : ℕ) (he : 1≤e)
    (hlo : 5*11^e≤n) (hhi : n<6*11^e)
    (b : Fin 11) (hb : 55+b.val=n/11^(e-1)) :
    let F := clearedTruncatedLog n
    let u : ℕ := PAdicBandReduction.lcmRange n/11^e
    ∃ W : ℤ, (cubePoly ℤ).resultant F 2 F.natDegree=11^2*W ∧
      (W : ZMod 11)=(u : ZMod 11)^2*(cubeNormTable (decide (e=1)) b : ZMod 11) := by
  dsimp only
  let F := clearedTruncatedLog n
  let u : ℕ := PAdicBandReduction.lcmRange n/11^e
  let α := cubePrefix (decide (e=1)) (decide (11^(e-1)%3=2)) b
  have hFdeg : F.natDegree=n := by
    rw [← Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective),
      clearedTruncatedLog_map_rat,natDegree_C_mul,Yamamura.Research.truncatedLog_natDegree (by
        have hz : 0<11^e := by positivity
        omega)]
    exact_mod_cast (PAdicBandReduction.lcmRange_pos n).ne'
  have hF2 : 2≤F.natDegree := by
    rw [hFdeg]
    have hp : 0<11^e := by positivity
    omega
  obtain ⟨a,c,hr,hnorm⟩ := resultant_cube_as_norm_with_rem F hF2
  have h := congrArg (Polynomial.map (Int.castRingHom (ZMod 121))) hr
  rw [map_modByMonic _ (cube_degree_monic ℤ).2] at h
  have hD : (cubePoly ℤ).map (Int.castRingHom (ZMod 121))=cubePoly (ZMod 121) := by
    simp [cubePoly,Polynomial.map_add,Polynomial.map_pow]
  rw [hD] at h
  have hrem := cleared_cube_remainder e n he hlo hhi b hb
  dsimp only at hrem
  change (F.map (Int.castRingHom (ZMod 121))) %ₘ cubePoly (ZMod 121) =
    C ((u:ZMod 121)*α.1)+C ((u:ZMod 121)*α.2)*X at hrem
  rw [hrem,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,Polynomial.map_C] at h
  have ha : (a : ZMod 121) = (u : ZMod 121)*α.1 := by
    simpa only [coeff_add,coeff_C_mul,coeff_C_zero,coeff_X_zero,
      Int.coe_castRingHom,mul_zero,add_zero] using (congrArg (fun P : (ZMod 121)[X] => P.coeff 0) h).symm
  have hc : (c : ZMod 121) = (u : ZMod 121)*α.2 := by
    simpa only [coeff_add,coeff_C_mul,coeff_C,coeff_X_one,Int.coe_castRingHom,
      Nat.one_ne_zero,not_false_eq_true,ite_false,zero_add,mul_one] using
      (congrArg (fun P : (ZMod 121)[X] => P.coeff 1) h).symm
  have ht := cube_prefix_exact (decide (e=1)) (decide (11^(e-1)%3=2)) b
  have htab : α.1%11=0 ∧ α.2%11=0 ∧
      ((α.1/11)*(α.1/11)-(α.1/11)*(α.2/11)+(α.2/11)*(α.2/11))%11=
        cubeNormTable (decide (e=1)) b := ⟨ht.1,ht.2.1,ht.2.2.1⟩
  obtain ⟨x,hx,hxr⟩ := divide_congruent_coord a (u:ℤ) α.1 htab.1 (by simpa only [Int.cast_natCast] using ha)
  obtain ⟨y,hy,hyr⟩ := divide_congruent_coord c (u:ℤ) α.2 htab.2.1 (by simpa only [Int.cast_natCast] using hc)
  refine ⟨cubeNorm x y,?_,?_⟩
  · rw [hnorm,hx,hy]
    unfold cubeNorm
    ring
  · have hh := congrArg (fun z : ℤ => (z : ZMod 11)) htab.2.2
    change (↑(_ % (↑(11:ℕ) : ℤ)) : ZMod 11) = _ at hh
    rw [ZMod.intCast_mod] at hh
    push_cast at hh
    change ((cubeNorm x y : ℤ) : ZMod 11)=(u : ZMod 11)^2*_
    unfold cubeNorm
    push_cast
    rw [hxr,hyr,Int.cast_natCast,← hh]
    ring

end Yamamura.Research.ElevenFifthCubeUnit
