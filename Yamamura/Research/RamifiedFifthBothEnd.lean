module

public import Yamamura.Research.RamifiedFifthSplitEnd
import all Yamamura.Research.RamifiedFifthSplitEnd
import all Yamamura.Research.RamifiedFifthCubeEnd
import all Yamamura.Research.RamifiedFiberTransfer
import all Yamamura.Research.RamifiedFiberDepthTwo
import all Yamamura.Research.RamifiedShallowSquareClass
import all Yamamura.Research.PAdicBandReduction
import Mathlib.Tactic

public noncomputable section

namespace Yamamura.Research.RamifiedFifthBothEnd

open Polynomial Finset
open scoped NNReal Classical
open PAdicBandReduction RamifiedFiberTransfer RamifiedActualFiberDiscr RamifiedFiberDepthTwo
open RamifiedFifthCubeEnd RamifiedFifthSplitEnd RamifiedShallowSquareClass
open CubeNormArithmetic ElevenFifthLinearCubeEnd ElevenFifthSingularDigits ElevenFifthCubeUnit

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local notation "E" => PadicAlgCl 11
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((11:ℕ):E)

private theorem strict_p : (v P)^2<v P := by
  rw [pow_two]
  exact mul_lt_of_lt_one_right (vp_pos (p:=11)) (vp_lt_one (p:=11))

private theorem shallow_of_tame_valuation_three (n m : ℕ) (hm : 0<m)
    (h0 : v (cleval n (1:E))=1)
    (w₁ w₂ : E) (hw1 : w₁^m=1) (hw2 : w₂^m=1)
    (hn1 : w₁≠1) (hn2 : w₂≠1) (hw : w₁≠w₂)
    (hv1 : v (cleval n w₁)=v P) (hv2 : v (cleval n w₂)=v P)
    (hr : v (sourceResultant n m : E)=(v P)^3) :
    ∀ z : E, z^m=1 → (v P)^2 < v (cleval n z) := by
  intro z hz
  by_cases h1 : z=1
  · rw [h1,h0]
    exact strict_p.trans (vp_lt_one (p:=11))
  by_cases hz1 : z=w₁
  · rw [hz1,hv1]
    exact strict_p
  by_cases hz2 : z=w₂
  · rw [hz2,hv2]
    exact strict_p
  let T := (P37CriticalGeometry.geom E m).roots.toFinset
  let f (z : E) := v (cleval n z)
  have hmT {z : E} (hz : z^m=1) (h1 : z≠1) : z∈T := by
    apply Multiset.mem_toFinset.mpr
    exact (mem_roots (P37CriticalGeometry.geom_monic hm).ne_zero).2
      ((P37CriticalGeometry.geom_isRoot_iff hm z).2 ⟨hz,h1⟩)
  have hf (w : E) (hw : w∈T) : f w≤1 := by
    have hh := (mem_roots (P37CriticalGeometry.geom_monic hm).ne_zero).1 (Multiset.mem_toFinset.mp hw)
    exact cleval_le_one (root_v_one hm.ne' ((P37CriticalGeometry.geom_isRoot_iff hm w).1 hh).1).le
  have hZ : z∈T := hmT hz h1
  have hW1 : w₁∈T.erase z := mem_erase.mpr ⟨Ne.symm hz1,hmT hw1 hn1⟩
  have hW2 : w₂∈(T.erase z).erase w₁ :=
    mem_erase.mpr ⟨Ne.symm hw,mem_erase.mpr ⟨Ne.symm hz2,hmT hw2 hn2⟩⟩
  have hp := hr
  rw [resultant_eval_cast n m hm,geom_product_finset hm,map_prod] at hp
  change ∏ x ∈ T,f x=(v P)^3 at hp
  rw [← mul_prod_erase T f hZ,← mul_prod_erase (T.erase z) f hW1,
    ← mul_prod_erase ((T.erase z).erase w₁) f hW2] at hp
  have hprod : (∏ x ∈ ((T.erase z).erase w₁).erase w₂,f x)≤1 := by
    apply prod_le_one
    intro w hw
    exact hf w (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hw)))
  have hbound : (v P)^3 ≤ f z * (v P)^2 := by
    rw [← hp]
    change f z*(v (cleval n w₁)*(v (cleval n w₂)*_))≤_
    rw [hv1,hv2,pow_two]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_of_le_one_right' hprod))
  rw [pow_succ'] at hbound
  have hP : 0<(v P)^2 := pow_pos (vp_pos (p:=11)) _
  have hVz : v P≤f z := le_of_mul_le_mul_right hbound hP
  exact strict_p.trans_le hVz

private theorem cube_resultant_cast_pair (n : ℕ) (z : E)
    (hz3 : z^3=1) (hz2 : z^2+z+1=0) :
    ((cubePoly ℤ).resultant (clearedTruncatedLog n) 2 (clearedTruncatedLog n).natDegree : E)
      = cleval n z*cleval n (z^2) := by
  let φ := Int.castRingHom E
  let F := clearedTruncatedLog n
  let A := F.map φ
  have hmap : (cubePoly ℤ).map φ=cubePoly E := by
    simp [cubePoly,Polynomial.map_add,Polynomial.map_pow]
  have hD : cubePoly E=(X-C z)*(X-C (z^2)) := by
    rw [show (X-C z)*(X-C (z^2))=
      (X^2-C (z+z^2)*X+C (z^3) : E[X]) by simp only [map_add,map_pow]; ring,
      hz3,show z+z^2= -1 by linear_combination hz2]
    simp [cubePoly,sub_eq_add_neg,add_assoc]
  have hA : A.natDegree≤F.natDegree := natDegree_map_le
  have hm := resultant_mul_left (X-C z) (X-C (z^2)) A F.natDegree hA
  rw [natDegree_X_sub_C,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hA,
    resultant_X_sub_C_left _ _ _ hA] at hm
  change φ _ = _
  rw [← resultant_map_map,hmap,hD]
  exact hm

private theorem table_ne_zero : ∀ b : Fin 11, (cubeNormTable false b:ZMod 11)≠0 := by decide +kernel

/-- In band five, the ramified simultaneous split and cube orbit has
odd valuation three in the tame comparison, with no next-digit exception. -/
theorem discr_nonsquare_fifth_ramified_both (s e a r : ℕ)
    (he : 2≤e) (ha : 1≤a) (hat : a+1≤e)
    (hs : s%2=1) (hn : s^2=3*r*11^a)
    (hr : 0<r) (hr5 : 5∣r) (hr11 : r%11≠0)
    (hlo : 5*11^e≤s^2) (hhi : s^2<6*11^e) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  let n := s^2
  let m := 3*r
  let F := clearedTruncatedLog n
  let u := PAdicBandReduction.lcmRange n/11^e
  let T := (cubeComp ℤ r).resultant F (cubeComp ℤ r).natDegree F.natDegree
  have hq : 0<11^e := by positivity
  have hpos : 0<n := by omega
  have hm : 0<m := by dsimp [m]; omega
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
  have hQ : 0<11^(e-1) := by positivity
  have hQe : 11^e=11*11^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤e)]
  have hbLo : 55≤n/11^(e-1) := (Nat.le_div_iff_mul_le hQ).2 (by rw [hQe] at hlo; omega)
  have hbHi : n/11^(e-1)<66 := (Nat.div_lt_iff_lt_mul hQ).2 (by rw [hQe] at hhi; omega)
  let b : Fin 11 := ⟨n/11^(e-1)-55,by omega⟩
  have hb : 55+b.val=n/11^(e-1) := by dsimp [b]; omega
  obtain ⟨W,hW,hWr⟩ := cube_resultant_divided e n (by omega) hlo hhi b hb
  rw [show decide (e=1)=false by simp [show e≠1 by omega]] at hWr
  have hw0 : (W:ZMod 11)≠0 := by rw [hWr]; exact mul_ne_zero (pow_ne_zero _ hu) (table_ne_zero b)
  have hT1 : T.natAbs.factorization 11=1 := tame_split_complement_valuation_one e n r
    (by omega) hr hr11' hr5 hlo hhi
  have hsrc : sourceResultant n m=(11^2*W)*T := by rw [tame_resultant_factor n r hpos hr,hW]
  have hCv : v (((cubePoly ℤ).resultant F 2 F.natDegree : ℤ) : E)=(v P)^2 := by
    change v (((cubePoly ℤ).resultant (clearedTruncatedLog n) 2 _ : ℤ) : E)=_
    rw [hW,Int.cast_mul,Int.cast_pow,map_mul,map_pow,int_unit_valuation hw0,mul_one]
    rfl
  have hval : v (sourceResultant n m : E)=(v P)^3 := by
    rw [hsrc,Int.cast_mul,Int.cast_mul,Int.cast_pow,map_mul,map_mul,map_pow,
      int_unit_valuation hw0,int_valuation_one T hT1,mul_one,pow_succ]
    rfl
  have hU : ¬ IsSquare (sourceResultant n m : ℚ_[11]) := by
    have hwP : ¬(11:ℤ)∣W := fun hh => hw0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hh)
    have hwf : W.natAbs.factorization 11=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => hwP (Int.natAbs_dvd_natAbs.1 h))
    have hwZ : W≠0 := by intro hz; apply hw0; simp [hz]
    have htZ : T≠0 := by intro hz; simp [hz] at hT1
    apply int_nonsquare_of_odd_valuation
    rw [hsrc,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,
      Nat.factorization_mul (Nat.mul_ne_zero (by decide) (by simpa using hwZ)) (by simpa using htZ),
      Nat.factorization_mul (by decide) (by simpa using hwZ),
      Finsupp.add_apply,Finsupp.add_apply,hwf,hT1]
    change Odd (((11:ℕ)^2).factorization 11+0+1)
    rw [Nat.factorization_pow_self (by decide : Nat.Prime 11)]
    decide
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
  have hpoly {x : E} (hx : IsPrimitiveRoot x 3) : x^2+x+1=0 := by
    have hh : (x^2+x+1)*(x-1)=0 := by linear_combination hx.pow_eq_one
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (hneq hx))
  have hsmall {x : E} (hx : IsPrimitiveRoot x 3) : v (cleval n x)≤v P :=
    eval_cube_small e n (by omega) hlo hhi x (hpoly hx) (root_v_one (by decide) hx.pow_eq_one).le
  have htw : z≠z^2 := by
    intro h
    have h0 := hz.pow_inj (i:=1) (j:=2) (by decide) (by decide) (by simpa using h)
    omega
  have hPair :
      v (cleval n z)*v (cleval n (z^2))=(v P)^2 := by
    rw [← map_mul,← cube_resultant_cast_pair n z hz.pow_eq_one (hpoly hz)]
    exact hCv
  have hvz : v (cleval n z)=v P := by
    apply le_antisymm (hsmall hz)
    apply le_of_mul_le_mul_right _ (vp_pos (p:=11))
    rw [← pow_two,← hPair]
    exact mul_le_mul' le_rfl (hsmall hz')
  have hvz' : v (cleval n (z^2))=v P := by
    rw [hvz,show (v P)^2=(v P)*(v P) from pow_two _] at hPair
    exact mul_left_cancel₀ (vp_pos (p:=11)).ne' hPair
  have hDepth := shallow_of_tame_valuation_three n m hm h1 z (z^2) (hzm hz) (hzm hz')
    (hneq hz) (hneq hz') htw hvz hvz' hval
  exact discr_nonsquare_of_tame_fiber s m a e 2 hm (by decide) hm11 ha hs hn
    (by omega) (by omega) hDepth hU

theorem hard_example_10065 :
    6*2^26≤4*(10065:ℕ)^2 ∧ 4*(10065:ℕ)^2<7*2^26 ∧
      ¬ IsSquare (Yamamura.truncatedLog (10065^2)).discr := by
  refine ⟨by decide,by decide,?_⟩
  exact discr_nonsquare_fifth_ramified_both 10065 7 2 279075
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Yamamura.Research.RamifiedFifthBothEnd
