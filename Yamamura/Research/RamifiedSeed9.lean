module

public import Yamamura.Research.RamifiedShallowSquareClass
import all Yamamura.Research.RamifiedShallowSquareClass
import all Yamamura.Research.P37CriticalGeometry
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases

public noncomputable section

open Polynomial Finset
open scoped NNReal

namespace Yamamura.Research.RamifiedSeed9

open P37CriticalGeometry RamifiedShallowSquareClass

private theorem resultant_remainder_step (f g q s : ℚ[X]) (m n d : ℕ)
    (hd : d ≤ m) (hq : q.natDegree+n≤m) (hg : g.natDegree≤n) (hs : s.natDegree≤d)
    (he : f=s+g*q) :
    f.resultant g m n = (-1:ℚ)^(m*n) * (g.coeff n)^(m-d) * g.resultant s n d := by
  rw [he,resultant_add_mul_left _ _ _ _ _ hq hg,
    ← show d+(m-d)=m from Nat.add_sub_of_le hd,resultant_add_left_deg _ _ _ _ _ hs,
    resultant_comm,← mul_assoc, mul_right_comm ((-1:ℚ) ^ (n*(m-d))),← pow_add]
  congr 1
  have h : d+(m-d)=m := Nat.add_sub_of_le hd
  rw [mul_comm d n,← mul_add,add_comm (m-d),h,mul_comm n m,mul_comm]

private theorem eq_of_coeff_prefix {f g : ℚ[X]} (hf : f.natDegree≤9) (hg : g.natDegree≤9)
    (h : ∀ i≤9, f.coeff i=g.coeff i) : f=g := by
  ext i
  by_cases hi : i≤9
  · exact h i hi
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by omega))]

private def f0 : ℚ[X] := C (1:ℚ) * X^8 + C (1:ℚ) * X^7 + C (1:ℚ) * X^6 + C (1:ℚ) * X^5 + C (1:ℚ) * X^4 + C (1:ℚ) * X^3 + C (1:ℚ) * X^2 + C (1:ℚ) * X^1 + C (1:ℚ) * X^0
private def raw : ℚ[X] := C (1/9:ℚ) * X^9 + C (1/8:ℚ) * X^8 + C (1/7:ℚ) * X^7 + C (1/6:ℚ) * X^6 + C (1/5:ℚ) * X^5 + C (1/4:ℚ) * X^4 + C (1/3:ℚ) * X^3 + C (1/2:ℚ) * X^2 + C (1:ℚ) * X^1
private def q0 : ℚ[X] := C (1/9:ℚ) * X^1 + C (1/72:ℚ) * X^0
private def f1 : ℚ[X] := C (1/56:ℚ) * X^7 + C (1/24:ℚ) * X^6 + C (3/40:ℚ) * X^5 + C (1/8:ℚ) * X^4 + C (5/24:ℚ) * X^3 + C (3/8:ℚ) * X^2 + C (7/8:ℚ) * X^1 + C (-1/72:ℚ) * X^0
private theorem geom_seed : geom ℚ 9 = f0 := by
  norm_num [geom,f0,Finset.sum_range_succ]; ring

private theorem harmonic_seed : seedHarmonicPoly 9 = raw := by
  norm_num [seedHarmonicPoly,raw,Finset.sum_range_succ]; ring

set_option maxHeartbeats 3000000 in
private theorem raw_step :
    f0.resultant raw 8 9 = f0.resultant f1 8 7 := by
  have he : raw=f1+f0*q0 := by
    unfold raw f1 f0 q0
    apply eq_of_coeff_prefix (by compute_degree!) (by compute_degree!)
    intro i hi
    interval_cases i <;>
      norm_num [coeff_add,coeff_mul,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,Finset.Nat.antidiagonal_succ]
  rw [he,resultant_add_mul_right]
  · change f0.resultant f1 8 (7+2) = _
    rw [resultant_add_right_deg]
    · have h : f0.coeff 8=1 := by norm_num [f0,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
      simp [h]
    · unfold f1
      compute_degree!
  · have hh : q0.natDegree ≤ 1 := by unfold q0; compute_degree!
    omega
  · unfold f0
    compute_degree!

private def q1 : ℚ[X] := C (56:ℚ) * X^1 + C (-224/3:ℚ) * X^0
private def f2 : ℚ[X] := C (-4/45:ℚ) * X^6 + C (-2/5:ℚ) * X^5 + C (-4/3:ℚ) * X^4 + C (-40/9:ℚ) * X^3 + C (-20:ℚ) * X^2 + C (604/9:ℚ) * X^1 + C (-1/27:ℚ) * X^0
set_option maxHeartbeats 3000000 in
private theorem step1 :
    f0.resultant f1 8 7 = (1/56:ℚ)^2 * f1.resultant f2 7 6 := by
  have he : f0=f2+f1*q1 := by
    unfold f0 f2 f1 q1
    apply eq_of_coeff_prefix (by compute_degree!) (by compute_degree!)
    intro i hi
    interval_cases i <;>
      norm_num [coeff_add,coeff_mul,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,Finset.Nat.antidiagonal_succ]
  have hc : f1.coeff 7 = (1/56:ℚ) := by
    norm_num [f1,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  have hq : q1.natDegree ≤ 1 := by unfold q1; compute_degree!
  rw [resultant_remainder_step _ _ _ _ 8 7 6 (by decide)
    (by omega) (by unfold f1; compute_degree!)
    (by unfold f2; compute_degree!) he,hc]
  norm_num

private def q2 : ℚ[X] := C (-45/224:ℚ) * X^1 + C (195/448:ℚ) * X^0
private def f3 : ℚ[X] := C (-3/160:ℚ) * X^5 + C (-3/16:ℚ) * X^4 + C (-15/8:ℚ) * X^3 + C (361/16:ℚ) * X^2 + C (-907/32:ℚ) * X^1 + C (1/448:ℚ) * X^0
set_option maxHeartbeats 3000000 in
private theorem step2 :
    f1.resultant f2 7 6 = (-4/45:ℚ)^2 * f2.resultant f3 6 5 := by
  have he : f1=f3+f2*q2 := by
    unfold f1 f3 f2 q2
    apply eq_of_coeff_prefix (by compute_degree!) (by compute_degree!)
    intro i hi
    interval_cases i <;>
      norm_num [coeff_add,coeff_mul,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,Finset.Nat.antidiagonal_succ]
  have hc : f2.coeff 6 = (-4/45:ℚ) := by
    norm_num [f2,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  have hq : q2.natDegree ≤ 1 := by unfold q2; compute_degree!
  rw [resultant_remainder_step _ _ _ _ 7 6 5 (by decide)
    (by omega) (by unfold f2; compute_degree!)
    (by unfold f3; compute_degree!) he,hc]
  norm_num

private def q3 : ℚ[X] := C (128/27:ℚ) * X^1 + C (-704/27:ℚ) * X^0
private def f4 : ℚ[X] := C (8/3:ℚ) * X^4 + C (-4328/27:ℚ) * X^3 + C (2108/3:ℚ) * X^2 + C (-42332/63:ℚ) * X^1 + C (4/189:ℚ) * X^0
set_option maxHeartbeats 3000000 in
private theorem step3 :
    f2.resultant f3 6 5 = (-3/160:ℚ)^2 * f3.resultant f4 5 4 := by
  have he : f2=f4+f3*q3 := by
    unfold f2 f4 f3 q3
    apply eq_of_coeff_prefix (by compute_degree!) (by compute_degree!)
    intro i hi
    interval_cases i <;>
      norm_num [coeff_add,coeff_mul,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,Finset.Nat.antidiagonal_succ]
  have hc : f3.coeff 5 = (-3/160:ℚ) := by
    norm_num [f3,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  have hq : q3.natDegree ≤ 1 := by unfold q3; compute_degree!
  rw [resultant_remainder_step _ _ _ _ 6 5 4 (by decide)
    (by omega) (by unfold f3; compute_degree!)
    (by unfold f4; compute_degree!) he,hc]
  norm_num

private def q4 : ℚ[X] := C (-9/1280:ℚ) * X^1 + C (-631/1280:ℚ) * X^0
private def f5 : ℚ[X] := C (-131251/1728:ℚ) * X^3 + C (244763/672:ℚ) * X^2 + C (-22654/63:ℚ) * X^1 + C (383/30240:ℚ) * X^0
set_option maxHeartbeats 3000000 in
private theorem step4 :
    f3.resultant f4 5 4 = (8/3:ℚ)^2 * f4.resultant f5 4 3 := by
  have he : f3=f5+f4*q4 := by
    unfold f3 f5 f4 q4
    apply eq_of_coeff_prefix (by compute_degree!) (by compute_degree!)
    intro i hi
    interval_cases i <;>
      norm_num [coeff_add,coeff_mul,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,Finset.Nat.antidiagonal_succ]
  have hc : f4.coeff 4 = (8/3:ℚ) := by
    norm_num [f4,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  have hq : q4.natDegree ≤ 1 := by unfold q4; compute_degree!
  rw [resultant_remainder_step _ _ _ _ 5 4 3 (by decide)
    (by omega) (by unfold f4; compute_degree!)
    (by unfold f5; compute_degree!) he,hc]
  norm_num

private def q5 : ℚ[X] := C (-4608/131251:ℚ) * X^1 + C (234186716672/120587775007:ℚ) * X^0
private def f6 : ℚ[X] := C (-14611321507388/844114425049:ℚ) * X^2 + C (111415314431612/4220572125245:ℚ) * X^1 + C (-14487657964/4220572125245:ℚ) * X^0
set_option maxHeartbeats 3000000 in
private theorem step5 :
    f4.resultant f5 4 3 = (-131251/1728:ℚ)^2 * f5.resultant f6 3 2 := by
  have he : f4=f6+f5*q5 := by
    unfold f4 f6 f5 q5
    apply eq_of_coeff_prefix (by compute_degree!) (by compute_degree!)
    intro i hi
    interval_cases i <;>
      norm_num [coeff_add,coeff_mul,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,Finset.Nat.antidiagonal_succ]
  have hc : f5.coeff 3 = (-131251/1728:ℚ) := by
    norm_num [f5,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  have hq : q5.natDegree ≤ 1 := by unfold q5; compute_degree!
  rw [resultant_remainder_step _ _ _ _ 4 3 2 (by decide)
    (by omega) (by unfold f5; compute_degree!)
    (by unfold f6; compute_degree!) he,hc]
  norm_num

private def q6 : ℚ[X] := C (110790862402106299/25248363564766464:ℚ) * X^1 + C (-6617386188347231584028904693433/461139946975279734923338295040:ℚ) * X^0
private def f7 : ℚ[X] := C (1848678911021301047893191948631/96070822286516611442362144800:ℚ) * X^1 + C (-21093169033984753330347089537/576424933719099668654172868800:ℚ) * X^0
set_option maxHeartbeats 3000000 in
private theorem step6 :
    f5.resultant f6 3 2 = (-14611321507388/844114425049:ℚ)^2 * f6.resultant f7 2 1 := by
  have he : f5=f7+f6*q6 := by
    unfold f5 f7 f6 q6
    apply eq_of_coeff_prefix (by compute_degree!) (by compute_degree!)
    intro i hi
    interval_cases i <;>
      norm_num [coeff_add,coeff_mul,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,Finset.Nat.antidiagonal_succ]
  have hc : f6.coeff 2 = (-14611321507388/844114425049:ℚ) := by
    norm_num [f6,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  have hq : q6.natDegree ≤ 1 := by unfold q6; compute_degree!
  rw [resultant_remainder_step _ _ _ _ 3 2 1 (by decide)
    (by omega) (by unfold f6; compute_degree!)
    (by unfold f7; compute_degree!) he,hc]
  norm_num

private def q7 : ℚ[X] := C (-1403721671907430559927716742438524725782400/1560496536076956963434302934480052507657919:ℚ) * X^1 + C (229446144341894694504960589711526517602951666060605706316736320/167463072086690272335212036716520306842935231630248904195933889:ℚ) * X^0
private def f8 : ℚ[X] := C (4086170366733569472014468622231401187056589995968099/87489577951405605679833789730193983618932862036580001:ℚ)
set_option maxHeartbeats 3000000 in
private theorem step7 :
    f6.resultant f7 2 1 = (1848678911021301047893191948631/96070822286516611442362144800:ℚ)^2 * f7.resultant f8 1 0 := by
  have he : f6=f8+f7*q7 := by
    unfold f6 f8 f7 q7
    apply eq_of_coeff_prefix (by compute_degree!) (by compute_degree!)
    intro i hi
    interval_cases i <;>
      norm_num [coeff_add,coeff_mul,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,Finset.Nat.antidiagonal_succ]
  have hc : f7.coeff 1 = (1848678911021301047893191948631/96070822286516611442362144800:ℚ) := by
    norm_num [f7,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  have hq : q7.natDegree ≤ 1 := by unfold q7; compute_degree!
  rw [resultant_remainder_step _ _ _ _ 2 1 0 (by decide)
    (by omega) (by unfold f7; compute_degree!)
    (by unfold f8; compute_degree!) he,hc]
  norm_num

theorem seed_exact :
    seedResultant 9 = (306236856729921117043081411/1626313721561225625600000000:ℚ) := by
  rw [seedResultant,geom_seed,harmonic_seed,raw_step,step1,step2,step3,step4,step5,step6,step7]
  rw [f8,resultant_C_right]
  norm_num

theorem seed_identity_exact : seedHarmonicAtOne 9=(7129/2520:ℚ) := by
  rw [seedHarmonicAtOne,harmonic_seed]
  norm_num [raw,eval_add,eval_mul,eval_pow,eval_C,eval_X]



open P37SplitSeed RamifiedSplitPadic SplitTowerFibers

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

local notation "Q" => ℚ_[11]
local notation "Z" => ℤ_[11]
local notation "E" => PadicAlgCl 11
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "Rnum" => 306236856729921117043081411
local notation "Rden" => 1626313721561225625600000000
local notation "Hnum" => 7129
local notation "Hden" => 2520

private def fractionZ (a b : ℕ) : Z := (a : Z)*(b : Z).inv

private theorem fractionZ_embed (a b : ℕ) (hb : ¬11∣b) :
    intToAlgCl 11 (fractionZ a b) = (a:E)/(b:E) := by
  have hh := congrArg (intToAlgCl 11) (padic_nat_mul_inv hb)
  rw [map_mul,map_natCast,map_one] at hh
  rw [fractionZ,map_mul,map_natCast,eq_inv_of_mul_eq_one_right hh,div_eq_mul_inv]

private theorem fractionZ_coe (a b : ℕ) (hb : ¬11∣b) :
    (fractionZ a b : Q) = (a:Q)/(b:Q) := by
  have hh := congrArg (fun x : Z => (x : Q)) (padic_nat_mul_inv hb)
  rw [PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_one] at hh
  rw [fractionZ,PadicInt.coe_mul,PadicInt.coe_natCast,eq_inv_of_mul_eq_one_right hh,div_eq_mul_inv]

private theorem fractionZ_red (a b : ℕ) (hb : ¬11∣b) :
    PadicInt.toZMod (fractionZ a b) = (a:ZMod 11)/(b:ZMod 11) := by
  have hh := congrArg (PadicInt.toZMod (p := 11)) (padic_nat_mul_inv hb)
  rw [map_mul,map_natCast,map_one] at hh
  rw [fractionZ,map_mul,map_natCast,eq_inv_of_mul_eq_one_right hh,div_eq_mul_inv]

private theorem seed_unit :
    v ((seedResultant 9 : ℚ) : E) = 1 := by
  rw [seed_exact,Rat.cast_div]
  change v (((Rnum : ℕ):E)/((Rden : ℕ):E))=1
  rw [← fractionZ_embed Rnum Rden (by decide)]
  apply vint_unit
  apply isUnit_of_red_ne_zero
  rw [fractionZ_red Rnum Rden (by decide)]
  decide +kernel

private theorem identity_unit :
    v ((seedHarmonicAtOne 9 : ℚ) : E) = 1 := by
  rw [seed_identity_exact,Rat.cast_div]
  change v (((Hnum : ℕ):E)/((Hden : ℕ):E))=1
  rw [← fractionZ_embed Hnum Hden (by decide)]
  apply vint_unit
  apply isUnit_of_red_ne_zero
  rw [fractionZ_red Hnum Hden (by decide)]
  decide +kernel

private theorem seed_product_nonsquare :
    ¬ IsSquare ((9:Q)*(seedResultant 9:Q)) := by
  let U := ((9:ℕ):Z)*fractionZ Rnum Rden
  have hc : (U:Q)=((9:Q)*(seedResultant 9:Q)) := by
    rw [seed_exact,Rat.cast_div]
    unfold U
    rw [PadicInt.coe_mul,PadicInt.coe_natCast,fractionZ_coe Rnum Rden (by decide)]
    push_cast
    rfl
  have hred : PadicInt.toZMod U=(2:ZMod 11) := by
    unfold U
    rw [map_mul,map_natCast,fractionZ_red Rnum Rden (by decide)]
    change ((9:ℕ):ZMod 11) * (((Rnum : ℕ):ZMod 11)/((Rden : ℕ):ZMod 11)) = 2
    rw [← ZMod.natCast_mod Rnum 11,← ZMod.natCast_mod Rden 11]
    change (9 : ZMod 11) * (10 / 1) = 2
    rw [div_one]
    decide +kernel
  rw [← hc]
  rintro ⟨a,ha⟩
  have haint : ‖a‖ ≤ 1 := by
    have hh := PadicInt.norm_le_one U
    rw [← PadicInt.norm_coe,ha,norm_mul] at hh
    by_contra! hlt
    nlinarith [norm_nonneg a]
  let b : Z := ⟨a,haint⟩
  have hab : U=b*b := Subtype.ext ha
  have he := congrArg (PadicInt.toZMod (p := 11)) hab
  rw [hred,map_mul] at he
  have hnone : ∀ j : ZMod 11, j*j≠2 := by decide +kernel
  exact hnone _ he.symm

private theorem mod4_even (k : ℕ) : (9*11^(2*k))%4=1 := by
  rw [pow_mul,Nat.mul_mod,Nat.pow_mod]
  simp

/-- The prime 11 witnesses this entire family although its primitive
ninth roots are not defined over Q_11. -/
theorem nine_eleven_nonsquare (k : ℕ) (hk : 0<k) :
    ¬ IsSquare ((Yamamura.truncatedLog (9*11^(2*k))).discr) := by
  apply nonsquare_even_of_seed (p := 11) 9 k (by decide) (by decide) hk
    (by decide) (mod4_even k) identity_unit
  · rw [seed_unit]
    exact (vp_lt_one (p := 11)).le
  · exact seed_product_nonsquare

/-- A member in the third dyadic quarter, beyond the finite square-root prefix. -/
theorem hard_degree_233436821409 :
    ¬ IsSquare ((Yamamura.truncatedLog 233436821409).discr) :=
  nine_eleven_nonsquare 5 (by decide)

theorem hard_degree_bounds :
    6*2^37 ≤ 4*(233436821409:ℕ) ∧ 4*(233436821409:ℕ)<7*2^37 ∧
      (483153:ℕ)^2=233436821409 ∧ 6001<483153 := by decide

end Yamamura.Research.RamifiedSeed9
