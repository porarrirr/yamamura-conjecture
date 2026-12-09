module

public import Yamamura.Research.ElevenFifthCubeUnit
public import Yamamura.Research.ElevenFifthCubeComplement
import all Yamamura.Research.ElevenFifthLinearCubeEnd
import all Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.DiscriminantObstructions
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.ElevenFifthCubeEnd

open Polynomial
open ElevenFifthSingularDigits ElevenFifthCubeUnit ElevenFifthCubeComplement
open ElevenFifthLinearCubeEnd CubeNormArithmetic PAdicBandReduction

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem table_nonsquare : ∀ b : Fin 11,
    (b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 ∨ b.val=5 ∨
      b.val=6 ∨ b.val=9 ∨ b.val=10) → ∀ x : ZMod 11,
    (cubeNormTable false b : ZMod 11)≠x*x := by decide +kernel

private theorem cancel_eleven_sq (x : ℤ) (h : IsSquare (11^2*x)) : IsSquare x := by
  obtain ⟨y,hy⟩ := h
  have hz := congrArg (Int.castRingHom (ZMod 11)) hy
  simp only [map_mul,map_pow,Int.coe_castRingHom] at hz
  rw [show ((11:ℤ):ZMod 11)=0 by decide,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at hz
  have h0 : (y : ZMod 11)=0 := (mul_eq_zero.mp hz.symm).elim id id
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  refine ⟨z,?_⟩
  rw [hz] at hy
  have hmul : (121:ℤ)*x=121*(z*z) := by linear_combination hy
  exact mul_left_cancel₀ (by decide : (121:ℤ)≠0) hmul

/-- The remaining nonsquare-unit branch of the fifth 11-adic band.
This concerns the actual rational discriminant even though its 11-adic
valuation is even. -/
theorem discr_nonsquare_fifth_cube_unit (s e : ℕ) (he : 2≤e)
    (hs : s%2=1) (h3 : 3∣s) (h5 : s%5≠0) (h11 : s%11≠0)
    (hlo : 5*11^e≤s^2) (hhi : s^2<6*11^e)
    (hb : let b := s^2/11^(e-1)-55
      b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=5 ∨ b=6 ∨ b=9 ∨ b=10) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  let n := s^2
  let m := n/3
  let F := clearedTruncatedLog n
  let J := cubeComp ℤ m
  let D := cubePoly ℤ
  let u := PAdicBandReduction.lcmRange n/11^e
  have hq : 0<11^e := by positivity
  have hn : 0<n := by omega
  have hnm : 3*m=n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (h3.trans (dvd_pow_self s (by decide : 2≠0)))
  have hm : 3≤m := by omega
  have hn2 : n%2=1 := by dsimp [n]; rw [pow_two,Nat.mul_mod,hs]
  have hmOdd : m%2=1 := by omega
  have hn4 : n%4=1 := by
    have h : s=2*(s/2)+1 := by omega
    change s^2%4=1
    conv_lhs => rw [h]
    rw [show (2*(s/2)+1)^2=4*((s/2)^2+s/2)+1 by ring]
    omega
  have hm5 : m%5≠0 := by
    intro hz
    have hh : n%5=0 := by rw [← hnm,Nat.mul_mod,hz]
    apply h5
    have hsn : (s : ZMod 5)^2=0 := by
      rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
      exact hh
    have hs0 : (s : ZMod 5)=0 := by
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      by_contra h0
      exact (pow_ne_zero _ h0) hsn
    rwa [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero] at hs0
  have hs11 : (s : ZMod 11)≠0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  have hn11 : (n : ZMod 11)≠0 := by dsimp [n]; rw [Nat.cast_pow]; exact pow_ne_zero _ hs11
  have hm11 : (m : ZMod 11)≠0 := by
    intro hz
    apply hn11
    rw [← hnm,Nat.cast_mul,hz,mul_zero]
  have hQ : 0<11^(e-1) := by positivity
  have hQe : 11^e=11*11^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤e)]
  have hbLo : 55≤n/11^(e-1) := (Nat.le_div_iff_mul_le hQ).2 (by rw [hQe] at hlo; omega)
  have hbHi : n/11^(e-1)<66 := (Nat.div_lt_iff_lt_mul hQ).2 (by rw [hQe] at hhi; omega)
  let b : Fin 11 := ⟨n/11^(e-1)-55,by omega⟩
  have hbEq : 55+b.val=n/11^(e-1) := by dsimp [b]; omega
  have hbNeg : b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 ∨ b.val=5 ∨
      b.val=6 ∨ b.val=9 ∨ b.val=10 := hb
  have hu : (u : ZMod 11)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact prime_not_dvd_lcmRange_div_pow (by decide) (by omega) (by rw [pow_succ']; omega)
  obtain ⟨W,hW,hWr⟩ := cube_resultant_divided e n (by omega) hlo hhi b hbEq
  rw [show decide (e=1)=false by simp [show e≠1 by omega]] at hWr
  obtain ⟨hT0,hT⟩ := complement_is_square_unit e m (by omega) hm11 hm hmOdd hm5
    (hnm.symm ▸ hlo) (hnm.symm ▸ hhi)
  let T := J.resultant F J.natDegree F.natDegree
  rw [hnm] at hT0 hT
  change (T : ZMod 11)≠0 at hT0
  change IsSquare (T : ZMod 11) at hT
  have hcrit : intCriticalProduct n=(11^2*W)*T := by
    unfold intCriticalProduct
    have hfEq : scaledTruncatedLog n=F := rfl
    have hGeo : geomSum (R:=ℤ) n=D*J := by rw [← hnm]; exact cube_factorization ℤ m
    have hGD : (geomSum (R:=ℤ) n).natDegree=n-1 := geomSum_natDegree hn
    have hJmon : J.Monic := by
      have hGmon : (geomSum (R:=ℤ) n).Monic := by
        have hg : geomSum (R:=ℤ) n=BandResultantCompression.geom ℤ (n-1) := by
          unfold geomSum BandResultantCompression.geom
          rw [Nat.sub_add_cancel (show 1≤n by omega)]
        rw [hg,Monic,leadingCoeff,BandResultantCompression.geom_natDegree]
        exact BandResultantCompression.geom_coeff_top _
      rw [hGeo] at hGmon
      exact (cube_degree_monic ℤ).2.of_mul_monic_left hGmon
    obtain ⟨hDd,hDm⟩ := cube_degree_monic ℤ
    have hJd : D.natDegree+J.natDegree=n-1 := by
      rw [hGeo,natDegree_mul hDm.ne_zero hJmon.ne_zero] at hGD
      exact hGD
    have hFdeg : F.natDegree=n := by
      rw [← Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective),
        clearedTruncatedLog_map_rat,natDegree_C_mul,truncatedLog_natDegree hn]
      exact_mod_cast (PAdicBandReduction.lcmRange_pos n).ne'
    have hv : Even (n*(n-1)) := (show Even (n-1) from ⟨(n-1)/2,by omega⟩).mul_left _
    rw [hfEq,resultant_comm,hv.neg_one_pow,one_mul,hGeo,← hJd,← hFdeg,
      resultant_mul_left D J F F.natDegree le_rfl,hDd,hW]
  intro hsq
  have hI := isSquare_int_of_isSquare_discr_mod_four_one hn4 hsq
  rw [hcrit,show (n:ℤ)*(11^2*W*T)=11^2*((n:ℤ)*W*T) by ring] at hI
  obtain ⟨x,hx⟩ := (cancel_eleven_sq _ hI).map (Int.castRingHom (ZMod 11))
  obtain ⟨t,ht⟩ := hT
  have ht0 : t≠0 := by intro hz; rw [ht,hz,zero_mul] at hT0; exact hT0 rfl
  simp only [map_mul,Int.coe_castRingHom,Int.cast_natCast] at hx
  rw [hWr,ht] at hx
  change ((n : ZMod 11) * ((u:ZMod 11)^2 * _) * (t*t) = x*x) at hx
  have hns : (n : ZMod 11)=(s : ZMod 11)^2 := Nat.cast_pow s 2
  rw [hns] at hx
  let z := (s : ZMod 11)*(u : ZMod 11)*t
  have hz : z≠0 := mul_ne_zero (mul_ne_zero hs11 hu) ht0
  apply table_nonsquare b hbNeg (x/z)
  field_simp [hz]
  dsimp [z]
  linear_combination hx

theorem hard_example_10041 :
    6*2^26≤4*(10041:ℕ)^2 ∧ 4*(10041:ℕ)^2<7*2^26 ∧
      ¬ IsSquare (Yamamura.truncatedLog (10041^2)).discr := by
  refine ⟨by decide,by decide,?_⟩
  exact discr_nonsquare_fifth_cube_unit 10041 7 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Yamamura.Research.ElevenFifthCubeEnd
