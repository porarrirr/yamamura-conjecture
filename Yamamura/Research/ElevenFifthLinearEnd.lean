module

public import Yamamura.Research.ElevenFifthLinearEval
public import Yamamura.Research.ElevenFullQuarter
import all Yamamura.Research.ElevenFullQuarter
import all Yamamura.Research.BandResultantIntegration
import all Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.DiscriminantObstructions
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.ElevenFifthLinearEnd
open Polynomial Finset
open ElevenFifthSingularDigits ElevenFifthLinearEval
open PrimeSquareModularResultant BandResultantCompression ElevenFullQuarter

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem geom_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : ℕ) : (geom R d).map f = geom S d := by
  simp [geom,Polynomial.map_sum]

private theorem geom_root81 (n : ℕ) (hn : 0<n) (h5 : 5∣n) :
    (geom (ZMod 121) (n-1)).eval 81=0 := by
  have h : (geom (ZMod 121) (n-1)).eval 81 * (81-1) = (81 : ZMod 121)^n-1 := by
    simpa only [geom, eval_finsetSum, eval_pow, eval_X,
      Nat.sub_add_cancel (show 1≤n by omega)] using geom_sum_mul (81 : ZMod 121) n
  obtain ⟨j,rfl⟩ := h5
  rw [pow_mul,show (81 : ZMod 121)^5=1 by decide,one_pow,sub_self] at h
  have hu : IsUnit ((81 : ZMod 121)-1) := by
    convert (ZMod.isUnit_iff_coprime 80 121).2 (by decide) using 1; decide
  exact hu.mul_left_eq_zero.mp h

private theorem geom_deriv_four (n : ℕ) (hn : 0<n)
    (hnp : (n : ZMod 11)≠0)
    (he : (geom (ZMod 11) (n-1)).eval 4=0) :
    (geom (ZMod 11) (n-1)).derivative.eval 4≠0 := by
  let G := geom (ZMod 11) (n-1)
  have hgeom : G*(X-1)=X^n-1 := by
    simpa only [G,geom,Nat.sub_add_cancel (show 1≤n by omega)] using
      geom_sum_mul (X : (ZMod 11)[X]) n
  have h := congrArg (fun A : (ZMod 11)[X] => A.derivative.eval 4) hgeom
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_one,sub_zero,mul_one,
    derivative_X_pow,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one] at h
  change G.eval 4=0 at he
  intro hz
  change G.derivative.eval 4=0 at hz
  rw [hz,he,zero_mul,zero_add] at h
  exact (mul_ne_zero hnp (pow_ne_zero _ (by decide : (4 : ZMod 11)≠0))) h.symm

private theorem coprime_of_rem_one {K : Type*} [CommRing K] (F H : K[X])
    (h : F %ₘ H=1) : IsCoprime F H := by
  refine ⟨1,-(F/ₘ H),?_⟩
  have he := modByMonic_add_div F H
  rw [h] at he
  linear_combination -he

private theorem geom_coprime_cube (n : ℕ) (hn : 0<n) (h3 : n%3=1) :
    IsCoprime (geom (ZMod 11) (n-1)) cubeFactor := by
  apply coprime_of_rem_one
  have he := fast_geom_remainder cubeFactor cube_monic (n-1)
  rw [Nat.sub_add_cancel (show 1≤n by omega),
    fast_snd_period_of_pair cubeFactor cube_monic 3 (congrArg Prod.fst cube_three)
      (congrArg Prod.snd cube_three),h3,cube_one] at he
  exact he.symm

private theorem geom_coprime_X (n : ℕ) :
    IsCoprime (geom (ZMod 11) (n-1)) X := by
  apply coprime_of_rem_one
  have h : (geom (ZMod 11) (n-1)).eval 0=1 := by
    simp [geom,geom_sum_succ]
  simpa using (modByMonic_X_sub_C_eq_C_eval (geom (ZMod 11) (n-1)) 0).trans
    (congrArg C h)

private theorem degree_cleared (n : ℕ) (hn : 0<n) :
    (PAdicBandReduction.clearedTruncatedLog n).natDegree=n := by
  rw [← Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective),
    PAdicBandReduction.clearedTruncatedLog_map_rat, natDegree_C_mul,
    Yamamura.Research.truncatedLog_natDegree hn]
  exact_mod_cast (PAdicBandReduction.lcmRange_pos n).ne'

/-- The actual unramified fifth-band odd-valuation witness for an odd
square root divisible by 5 and not by 3 or 11. The simultaneous cube-root
branch is treated in the paper classification, not in this endpoint. -/
theorem discr_nonsquare_fifth_of_five_not_three (s e : ℕ) (he : 1≤e)
    (hs : s%2=1) (h5 : 5∣s) (h3 : s%3≠0) (h11 : s%11≠0)
    (hlo : 5*11^e≤s^2) (hhi : s^2<6*11^e) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  let n := s^2
  let F := PAdicBandReduction.clearedTruncatedLog n
  let G := geom ℤ (n-1)
  let F2 := F.map (Int.castRingHom (ZMod 121))
  let G2 := G.map (Int.castRingHom (ZMod 121))
  let G1 := geom (ZMod 11) (n-1)
  let F1 := F.map (Int.castRingHom (ZMod 11))
  let Q := G2 /ₘ (X-C 81)
  let Q1 := Q.map (reduce 11)
  have hq : 0<11^e := by positivity
  have hn : 0<n := by omega
  have hband : n/11^e=5 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).2 hhi)
    · exact (Nat.le_div_iff_mul_le hq).2 hlo
  have hs0 : (s : ZMod 11)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    exact h11
  have hn0 : (n : ZMod 11)≠0 := by dsimp [n]; rw [Nat.cast_pow]; exact pow_ne_zero _ hs0
  have hn4 : n%4=1 := by
    have h : s=2*(s/2)+1 := by omega
    change s^2%4=1
    conv_lhs => rw [h]
    rw [show (2*(s/2)+1)^2=4*((s/2)^2+s/2)+1 by ring]
    omega
  have hn3 : n%3=1 := by
    have hc : s%3=1 ∨ s%3=2 := by omega
    change s^2%3=1
    rw [pow_two,Nat.mul_mod]
    rcases hc with h|h <;> rw [h]
  have hGm : G.Monic := by
    rw [Monic,leadingCoeff,geom_natDegree]
    exact geom_coeff_top _
  have H0 : G2.eval 81=0 := by
    change ((geom ℤ (n-1)).map (Int.castRingHom (ZMod 121))).eval 81=0
    rw [geom_map]
    exact geom_root81 n hn (h5.trans (dvd_pow_self s (by decide : 2≠0)))
  have hF12 : n<11^(e+1) := by
    rw [pow_succ (11:ℕ) e,Nat.mul_comm (11^e) 11]
    exact lt_trans hhi (Nat.mul_lt_mul_of_pos_right (by decide : 6<11) hq)
  have hFsl : 11^e≤n := by omega
  have H1 : reduce 11 (F2.eval 81)=0 ∧ F2.eval 81≠0 := by
    have h := cleared_eval81_eq e n he hlo hhi
    dsimp only at h
    change F2.eval 81 = _ at h
    obtain ⟨hval,hl,hu⟩ := linear_prefix_exact (decide (e=1))
      ⟨n/11^(e-1)-55,by
        have hq0 : 0<11^(e-1) := by positivity
        have he0 : 11^e=11*11^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel he]
        have hh : n/11^(e-1)<66 := (Nat.div_lt_iff_lt_mul hq0).2 (by rw [he0] at hhi; omega)
        omega⟩
    rw [h,hval,Nat.cast_mul]
    constructor
    · have hz : reduce 11 ((11:ℕ):ZMod 121)=0 := by
        change reduce 11 ((11:ℕ):ZMod (11^2))=0
        rw [map_natCast]
        decide
      rw [map_mul,map_mul,hz,zero_mul,mul_zero]
    · have hunit : IsUnit ((PAdicBandReduction.lcmRange n/11^e : ℕ):ZMod 121) := by
        exact (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 11) (by decide : 0<2)).2
          (PAdicBandReduction.prime_not_dvd_lcmRange_div_pow (by decide) hFsl hF12)
      apply hunit.mul_right_eq_zero.not.mpr
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
      intro hd
      have hle := Nat.le_of_dvd (Nat.mul_pos (by decide : 0<11) hl) hd
      omega
  have hred81 : reduce 11 (81 : ZMod 121)=4 := by
    rw [show (81 : ZMod 121)=((81:ℕ):ZMod 121) from rfl,map_natCast]
    decide
  have hGred : G2.map (reduce 11)=G1 := by
    change ((geom ℤ (n-1)).map (Int.castRingHom (ZMod 121))).map (reduce 11) = _
    rw [geom_map]
    exact geom_map (reduce 11) (n-1)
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
    have h := geom_coprime_X n
    change IsCoprime G1 X at h
    rw [hGfac] at h
    exact h.of_mul_left_right
  have hQC : IsCoprime Q1 cubeFactor := by
    have h := geom_coprime_cube n hn hn3
    change IsCoprime G1 cubeFactor at h
    rw [hGfac] at h
    exact h.of_mul_left_right
  have hGfour : G1.eval 4=0 := by rw [hGfac]; simp
  have hQA : IsCoprime Q1 (X-C 4) := by
    rw [hQred]
    exact (isCoprime_of_is_root_of_eval_derivative_ne_zero G1 4
      (geom_deriv_four n hn hn0 hGfour)).symm
  have hcop : IsCoprime Q1 F1 := by
    obtain ⟨c,hc,hh⟩ := cleared_shape (p:=11) (e:=e) (n:=n) (by decide) he hFsl hF12
    change F1 = _ at hh
    rw [hband,fifth_factor] at hh
    have hc' : IsCoprime Q1 (C c) := by
      refine ⟨0,C c⁻¹,?_⟩
      rw [zero_mul,zero_add,← C_mul,inv_mul_cancel₀ hc,C_1]
    rw [hh]
    exact (hc'.mul_right (hQX.mul_right (hQA.pow_right.mul_right hQC))).pow_right
  have Hn : ¬ IsSquare ((n:ℤ)*G.resultant F G.natDegree F.natDegree) :=
    nonsquare_of_linear_lift_coprime (p:=11) G F hGm 81 n
      (by simpa only [Int.cast_natCast] using hn0) H0 H1.1 H1.2 (by
        change IsCoprime Q1 (F2.map (reduce 11))
        rw [hFred]
        exact hcop)
  intro hsq
  have hcontra := Yamamura.Research.isSquare_int_of_isSquare_discr_mod_four_one hn4 hsq
  apply Hn
  have hFdeg : F.natDegree=n := degree_cleared n hn
  have hGdeg : G.natDegree=n-1 := geom_natDegree _
  have hcrit : Yamamura.Research.intCriticalProduct n =
      G.resultant F (n-1) n := by
    unfold Yamamura.Research.intCriticalProduct
    have hgEq : geomSum (R:=ℤ) n=G := by
      dsimp [geomSum,G,geom]
      rw [Nat.sub_add_cancel (show 1≤n by omega)]
    have hfEq : scaledTruncatedLog n=F := by
      unfold scaledTruncatedLog F PAdicBandReduction.clearedTruncatedLog
      rfl
    rw [hgEq,hfEq]
    have hev : Even (n*(n-1)) := (show Even (n-1) from ⟨(n-1)/2,by omega⟩).mul_left _
    rw [resultant_comm,hev.neg_one_pow,one_mul]
  rwa [hFdeg,hGdeg,← hcrit]


theorem hard_example_10045 :
    6*2^26≤4*(10045:ℕ)^2 ∧ 4*(10045:ℕ)^2<7*2^26 ∧
      ¬ IsSquare (Yamamura.truncatedLog (10045^2)).discr := by
  refine ⟨by decide,by decide,?_⟩
  exact discr_nonsquare_fifth_of_five_not_three 10045 7 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Yamamura.Research.ElevenFifthLinearEnd
