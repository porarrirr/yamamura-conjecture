module

public import Yamamura.Research.ElevenFifthLinearEnd
public import Yamamura.Research.CubeNormArithmetic
public import Yamamura.Research.PrimeSquareModularValuation
import Yamamura.Research.LongPrimeLocalDegree
import Yamamura.Research.JordanPrimeInterval
import all Yamamura.Research.ElevenFifthLinearEnd
import all Yamamura.Research.ElevenFullQuarter
import all Yamamura.Research.BandResultantIntegration
import all Yamamura.Research.PAdicBandReduction
import all Yamamura.Research.DiscriminantObstructions
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.ElevenFifthLinearCubeEnd
open Polynomial Finset
open CubeNormArithmetic PrimeSquareModularValuation PrimeSquareModularResultant
open ElevenFifthSingularDigits ElevenFifthLinearEval ElevenFifthLinearEnd
open BandResultantCompression ElevenFullQuarter

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private noncomputable def cubeComp (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  (geomSum m).comp (X^3)

private theorem cubeComp_sum (R : Type*) [CommRing R] (m : ℕ) :
    cubeComp R m = ∑ i ∈ range m, (X^3 : R[X])^i := by
  simp [cubeComp,geomSum,Polynomial.sum_comp]

private theorem cubeComp_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (m : ℕ) : (cubeComp R m).map f=cubeComp S m := by
  simp [cubeComp_sum,Polynomial.map_sum]

private theorem cube_factorization (R : Type*) [CommRing R] [IsDomain R] (m : ℕ) :
    geomSum (R:=R) (3*m)=cubePoly R*cubeComp R m := by
  apply mul_right_cancel₀ (show (X-1 : R[X])≠0 by simpa only [C_1] using X_sub_C_ne_zero (1:R))
  rw [geomSum_mul_X_sub_one]
  have h : cubeComp R m*(X^3-1)=X^(3*m)-1 := by
    rw [cubeComp_sum,pow_mul,geom_sum_mul]
  rw [← h]
  unfold cubePoly
  ring

private theorem cubeFactor_eq : cubeFactor=cubePoly (ZMod 11) := by
  simp [cubeFactor,cubePoly,EuclideanResultant.polynomial,pow_two,add_assoc]

private theorem cubeComp_coprime (m : ℕ) (hm : (m : ZMod 11)≠0) :
    IsCoprime (cubeComp (ZMod 11) m) cubeFactor := by
  let H := cubeFactor
  let f := AdjoinRoot.mk H
  have hx : f ((X : (ZMod 11)[X])^3)=1 := by
    have hd : H∣(X : (ZMod 11)[X])^3-1 := by
      refine ⟨X-1,?_⟩
      unfold H
      rw [cubeFactor_eq]
      unfold cubePoly
      ring
    have h := (AdjoinRoot.mk_eq_mk (f:=H)).2 hd
    simpa only [map_one] using h
  have hv : f (cubeComp (ZMod 11) m)=f (C (m : ZMod 11)) := by
    rw [cubeComp_sum,map_sum]
    simp only [map_pow,hx,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
    rw [map_natCast (C : ZMod 11 →+* (ZMod 11)[X]), map_natCast]
  have hrem := congrArg (AdjoinRoot.modByMonicHom cube_monic) hv
  change ((cubeComp (ZMod 11) m) %ₘ H) = (C (m : ZMod 11)) %ₘ H at hrem
  have hcdeg : (C (m : ZMod 11)).degree < H.degree := by
    rw [degree_C hm, degree_eq_natDegree cube_monic.ne_zero, cube_deg]
    decide
  rw [(modByMonic_eq_self_iff cube_monic).2 hcdeg] at hrem
  refine ⟨C (m : ZMod 11)⁻¹,-C (m : ZMod 11)⁻¹*(cubeComp (ZMod 11) m /ₘ H),?_⟩
  have ho := modByMonic_add_div (cubeComp (ZMod 11) m) H
  rw [hrem] at ho
  have hi : C (m : ZMod 11)⁻¹*C (m : ZMod 11)=1 := by rw [← C_mul,inv_mul_cancel₀ hm,C_1]
  change C (m : ZMod 11)⁻¹*cubeComp (ZMod 11) m+
      (-C (m : ZMod 11)⁻¹*(cubeComp (ZMod 11) m /ₘ H))*H=1
  linear_combination -(C (m : ZMod 11)⁻¹)*ho+hi

private theorem eval_status (e n : ℕ) (he : 1≤e) (hlo : 5*11^e≤n) (hhi : n<6*11^e) :
    let F2 := (PAdicBandReduction.clearedTruncatedLog n).map (Int.castRingHom (ZMod 121))
    reduce 11 (F2.eval 81)=0 ∧ F2.eval 81≠0 := by
  dsimp only
  have hFsl : 11^e≤n := by omega
  have hF12 : n<11^(e+1) := by
    rw [pow_succ (11:ℕ) e,Nat.mul_comm (11^e) 11]
    exact lt_trans hhi (Nat.mul_lt_mul_of_pos_right (by decide : 6<11) (by positivity))
  have h := cleared_eval81_eq e n he hlo hhi
  dsimp only at h
  obtain ⟨hval,hl,hu⟩ := linear_prefix_exact (decide (e=1))
    ⟨n/11^(e-1)-55,by
      have hq0 : 0<11^(e-1) := by positivity
      have he0 : 11^e=11*11^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel he]
      have hh : n/11^(e-1)<66 := (Nat.div_lt_iff_lt_mul hq0).2 (by rw [he0] at hhi; omega)
      omega⟩
  rw [h,hval,Nat.cast_mul]
  constructor
  · have hz : reduce 11 ((11:ℕ):ZMod 121)=0 := by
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

private theorem int_critical_ne_zero (n : ℕ) (hn : 12≤n) :
    intCriticalProduct n≠0 := by
  obtain ⟨p,q,hp,hq,hpq,hp1,hp2,hq1,hq2⟩ :=
    JordanPrimeInterval.exists_two_primes_mid n hn
  have hi := LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes
    n p q hp hq hpq hp1 hp2 hq1 hq2
  have hsep := (Polynomial.separable_def _).mp hi.separable
  rw [truncatedLog_derivative] at hsep
  have hL : (lcmRange n : ℚ)≠0 := by exact_mod_cast (lcmRange_pos n).ne'
  have hc : IsCoprime (C (lcmRange n : ℚ)) (geomSum n) := by
    refine ⟨C ((lcmRange n : ℚ)⁻¹),0,?_⟩
    rw [zero_mul,add_zero,← C_mul,inv_mul_cancel₀ hL,C_1]
  have hp := (resultant_ne_zero _ _ (hc.mul_left hsep))
  intro hz
  unfold intCriticalProduct at hz
  have hh := congrArg (Int.castRingHom ℚ) hz
  rw [← resultant_map_map,scaledTruncatedLog_map_rat,geomSum_map,map_zero] at hh
  have hd : (C (lcmRange n : ℚ)*Yamamura.truncatedLog n).natDegree=n := by
    rw [natDegree_C_mul hL,truncatedLog_natDegree (by omega)]
  have hg : (geomSum (R:=ℚ) n).natDegree=n-1 := geomSum_natDegree (by omega)
  apply hp
  change (C (lcmRange n : ℚ)*Yamamura.truncatedLog n).resultant (geomSum n)
    (C (lcmRange n : ℚ)*Yamamura.truncatedLog n).natDegree (geomSum (R:=ℚ) n).natDegree=0
  rwa [hd,hg]


/-- Odd valuation at the split order-five root remains decisive even
when the two nonsplit cube roots are simultaneously singular. -/
theorem discr_nonsquare_fifth_of_five_and_three (s e : ℕ)
    (he : 1≤e) (hs : s%2=1) (h5 : 5∣s) (h3 : 3∣s) (h11 : s%11≠0)
    (hlo : 5*11^e≤s^2) (hhi : s^2<6*11^e) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  let n := s^2
  let m := n/3
  have hn3 : 3∣n := h3.trans (dvd_pow_self s (by decide : 2≠0))
  have hnm : 3*m=n := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel hn3
  have hn5 : 5∣n := h5.trans (dvd_pow_self s (by decide : 2≠0))
  let F := PAdicBandReduction.clearedTruncatedLog n
  let D := cubePoly ℤ
  let J := cubeComp ℤ m
  let G1 := geom (ZMod 11) (n-1)
  let F1 := F.map (Int.castRingHom (ZMod 11))
  let F2 := F.map (Int.castRingHom (ZMod 121))
  let J2 := J.map (Int.castRingHom (ZMod 121))
  let J1 := cubeComp (ZMod 11) m
  let Q2 := J2 /ₘ (X-C 81)
  let Q1 := Q2.map (reduce 11)
  have hq : 0<11^e := by positivity
  have hq11 : 11≤11^e := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<(11:ℕ)) he)
  have hn : 0<n := by omega
  have hn12 : 12≤n := by omega
  have hband : n/11^e=5 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).2 hhi)
    · exact (Nat.le_div_iff_mul_le hq).2 hlo
  have hs0 : (s : ZMod 11)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    exact h11
  have hn0 : (n : ZMod 11)≠0 := by dsimp [n]; rw [Nat.cast_pow]; exact pow_ne_zero _ hs0
  have hm0 : (m : ZMod 11)≠0 := by
    intro hz
    apply hn0
    rw [← hnm,Nat.cast_mul,hz,mul_zero]
  have hn4 : n%4=1 := by
    have h : s=2*(s/2)+1 := by omega
    change s^2%4=1
    conv_lhs => rw [h]
    rw [show (2*(s/2)+1)^2=4*((s/2)^2+s/2)+1 by ring]
    omega
  obtain ⟨hDd,hDm⟩ := cube_degree_monic ℤ
  have hGeo : geomSum (R:=ℤ) n=D*J := by
    rw [← hnm]
    exact cube_factorization ℤ m
  have hGeoDegree : (geomSum (R:=ℤ) n).natDegree=n-1 := geomSum_natDegree hn
  have hJm : J.Monic := by
    have h : (geomSum (R:=ℤ) n).Monic := by
      have hsum : geomSum (R:=ℤ) n=geom ℤ (n-1) := by
        unfold geomSum geom
        rw [Nat.sub_add_cancel (show 1≤n by omega)]
      rw [hsum,Monic,leadingCoeff,geom_natDegree]
      exact geom_coeff_top _
    rw [hGeo] at h
    exact hDm.of_mul_monic_left h
  have hJd : D.natDegree+J.natDegree=n-1 := by
    rw [hGeo,natDegree_mul hDm.ne_zero hJm.ne_zero] at hGeoDegree
    exact hGeoDegree
  have hFdeg : F.natDegree=n := degree_cleared n hn
  have hGeo1 : G1=cubeFactor*J1 := by
    have hg : G1=geomSum (R:=ZMod 11) n := by
      dsimp [G1,geom,geomSum]
      rw [Nat.sub_add_cancel (show 1≤n by omega)]
    rw [hg,← hnm,cubeFactor_eq]
    exact cube_factorization (ZMod 11) m
  have hGeo2 : geom (ZMod 121) (n-1)=cubePoly (ZMod 121)*J2 := by
    have h := congrArg (Polynomial.map (Int.castRingHom (ZMod 121))) hGeo
    rw [geomSum_map,Polynomial.map_mul,cubeComp_map] at h
    change geomSum (R:=ZMod 121) n=(D.map _)*cubeComp (ZMod 121) m at h
    have hD : D.map (Int.castRingHom (ZMod 121))=cubePoly (ZMod 121) := by
      simp [D,cubePoly,Polynomial.map_add,Polynomial.map_pow]
    rw [hD] at h
    simpa [geom,geomSum, J2,J,cubeComp_map,Nat.sub_add_cancel (show 1≤n by omega)] using h
  have hroot : J2.eval 81=0 := by
    have h := geom_root81 n hn hn5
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
    change ((cubeComp ℤ m).map (Int.castRingHom (ZMod 121))).map (reduce 11)=_
    rw [cubeComp_map]
    exact cubeComp_map (reduce 11) m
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
    have h := geom_coprime_X n
    change IsCoprime G1 X at h
    rw [hGeo1,hJfac] at h
    exact h.of_mul_left_right.of_mul_left_right
  have hQC : IsCoprime Q1 cubeFactor := by
    have h := cubeComp_coprime m hm0
    change IsCoprime J1 cubeFactor at h
    rw [hJfac] at h
    exact h.of_mul_left_right
  have hJfour : J1.eval 4=0 := by rw [hJfac]; simp
  have hGfour : G1.eval 4=0 := by rw [hGeo1,eval_mul,hJfour,mul_zero]
  have hJder : J1.derivative.eval 4≠0 := by
    intro hz
    apply geom_deriv_four n hn hn0 hGfour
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
  let A := (n:ℤ)*J.resultant F J.natDegree F.natDegree
  let B := D.resultant F D.natDegree F.natDegree
  have hA : A.natAbs.factorization 11=1 :=
    exact_one_of_linear_lift_coprime (p:=11) J F hJm 81 n
      (by simpa only [Int.cast_natCast] using hn0) hroot hsEval.1 hsEval.2 (by
        change IsCoprime Q1 (F2.map (reduce 11))
        rw [hFred]
        exact hcop)
  have hcrit : intCriticalProduct n = B * J.resultant F J.natDegree F.natDegree := by
    unfold intCriticalProduct
    have hfEq : scaledTruncatedLog n=F := by
      unfold scaledTruncatedLog F PAdicBandReduction.clearedTruncatedLog
      rfl
    have hev : Even (n*(n-1)) := (show Even (n-1) from ⟨(n-1)/2,by omega⟩).mul_left _
    rw [hfEq,resultant_comm,hev.neg_one_pow,one_mul,hGeo]
    have hh := resultant_mul_left D J F F.natDegree le_rfl
    rw [hJd,hFdeg] at hh
    rw [hFdeg]
    simpa [B,hFdeg] using hh
  have hB0 : B≠0 := by
    intro hz
    rw [hz,zero_mul] at hcrit
    exact int_critical_ne_zero n hn12 hcrit
  obtain ⟨a,b,hNorm⟩ := resultant_cube_as_norm F (by omega)
  have hB : Even (B.natAbs.factorization 11) := by
    change Even ((D.resultant F D.natDegree F.natDegree).natAbs.factorization 11)
    rw [hDd,hNorm]
    apply even_eleven_factorization_norm
    intro hz
    apply hB0
    change D.resultant F D.natDegree F.natDegree=0
    rwa [hDd,hNorm]
  have hA0 : A.natAbs≠0 := by
    intro hz
    simp [hz] at hA
  have hf : (n : ℤ)*intCriticalProduct n=B*A := by
    rw [hcrit]
    dsimp [A]
    ring
  intro hsq
  have hh := isSquare_int_of_isSquare_discr_mod_four_one hn4 hsq
  rw [hf] at hh
  obtain ⟨z,hz⟩ := hh
  have hz0 : z.natAbs≠0 := by
    intro h
    rw [Int.natAbs_eq_zero] at h
    rw [h,mul_zero] at hz
    exact mul_ne_zero hB0 (by simpa using hA0) hz
  have hBabs : B.natAbs≠0 := by simpa using hB0
  have hleft : (B*A).natAbs.factorization 11=B.natAbs.factorization 11+1 := by
    rw [Int.natAbs_mul,Nat.factorization_mul hBabs hA0,Finsupp.add_apply,hA]
  have hright : (z*z).natAbs.factorization 11=z.natAbs.factorization 11+z.natAbs.factorization 11 := by
    rw [Int.natAbs_mul,Nat.factorization_mul hz0 hz0,Finsupp.add_apply]
  have heq := congrArg (fun x : ℤ => x.natAbs.factorization 11) hz
  rw [hleft,hright] at heq
  obtain ⟨j,hj⟩ := hB
  omega

theorem discr_nonsquare_fifth_of_five (s e : ℕ)
    (he : 1≤e) (hs : s%2=1) (h5 : 5∣s) (h11 : s%11≠0)
    (hlo : 5*11^e≤s^2) (hhi : s^2<6*11^e) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  by_cases h3 : 3∣s
  · exact discr_nonsquare_fifth_of_five_and_three s e he hs h5 h3 h11 hlo hhi
  · exact discr_nonsquare_fifth_of_five_not_three s e he hs h5
      (by rwa [Nat.dvd_iff_mod_eq_zero] at h3) h11 hlo hhi

theorem hard_example_10035 :
    6*2^26≤4*(10035:ℕ)^2 ∧ 4*(10035:ℕ)^2<7*2^26 ∧
      ¬ IsSquare (Yamamura.truncatedLog (10035^2)).discr := by
  refine ⟨by decide,by decide,?_⟩
  exact discr_nonsquare_fifth_of_five_and_three 10035 7 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Yamamura.Research.ElevenFifthLinearCubeEnd
