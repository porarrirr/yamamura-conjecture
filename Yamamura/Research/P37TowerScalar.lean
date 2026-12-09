module

public import Yamamura.Research.P37SplitSeed
public import Yamamura.Research.RamifiedSplitPadic
public import Yamamura.Research.RamifiedActualLayerPartition
import all Yamamura.Target
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset
open scoped Yamamura.Research.P37SplitSeed NNReal

namespace Yamamura.Research.P37TowerScalar

open P37SplitSeed RamifiedActualDifference RamifiedSplitPadic RamifiedActualLayerPartition RamifiedLayerIndex

def fieldH {E : Type*} [Field E] (N : ℕ) (w : E) : E :=
  ∑ j ∈ range (N+1), w^j/(j : E)

def fieldUnits {E : Type*} [Field E] (p N : ℕ) (w : E) : E :=
  ∑ j ∈ (range (N+1)).filter (fun j => ¬p ∣ j), w^j/(j : E)

private theorem fieldH_split {E : Type*} [Field E] {p : ℕ} (hp : 0 < p) (M : ℕ) (w : E) :
    fieldH (p*M) w = fieldUnits p (p*M) w + (p : E)⁻¹*fieldH M (w^p) := by
  rw [fieldH,fieldUnits,fieldH,mul_sum,
    ← sum_filter_add_sum_filter_not (range (p*M+1)) (fun j => p ∣ j),add_comm]
  congr 1
  rw [sum_multiples hp M]
  refine sum_congr rfl fun j hj => ?_
  simp only [Nat.cast_mul, ← pow_mul, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem target_eval_eq_fieldH {E : Type*} [Field E] [CharZero E] (N : ℕ) (w : E) :
    ((Yamamura.truncatedLog N).map (Rat.castHom E)).eval w = 1+fieldH N w := by
  unfold Yamamura.truncatedLog fieldH
  rw [sum_range_succ']
  simp only [Polynomial.map_add,Polynomial.map_one,Polynomial.map_sum,
    Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,eval_add,eval_one,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_div₀,map_one,map_natCast,
    pow_zero,Nat.cast_zero,div_zero,add_zero]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [one_div,div_eq_mul_inv,mul_comm]

private def unitH (N : ℕ) (w : ℤ_[37]) : ℤ_[37] :=
  ∑ j ∈ (range (N+1)).filter (fun j => ¬37 ∣ j), w^j*(j : ℤ_[37]).inv

private theorem map_inv_of_unit_index {j : ℕ} (hj : ¬37 ∣ j) :
    intToAlgCl 37 (j : ℤ_[37]).inv = (j : PadicAlgCl 37)⁻¹ := by
  have h := congrArg (intToAlgCl 37) (padic_nat_mul_inv hj)
  simp only [map_mul,map_natCast,map_one] at h
  exact eq_inv_of_mul_eq_one_right h

private theorem map_unitH (N : ℕ) (w : ℤ_[37]) :
    intToAlgCl 37 (unitH N w) = fieldUnits 37 N (intToAlgCl 37 w) := by
  rw [unitH,fieldUnits,map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_mul,map_pow,map_inv_of_unit_index (mem_filter.mp hj).2,div_eq_mul_inv]

private theorem map_harmonicSeed (w : ℤ_[37]) :
    intToAlgCl 37 (harmonicSeed w) = fieldH 9 (intToAlgCl 37 w) := by
  rw [harmonicSeed,map_sum,fieldH]
  conv_rhs => rw [sum_range_succ']
  have hz : (intToAlgCl 37 w)^0 / ((0 : ℕ) : PadicAlgCl 37) = 0 := by simp
  rw [hz,add_zero]
  refine sum_congr rfl fun j hj => ?_
  have hd : ¬37 ∣ j+1 := by
    intro h
    have := Nat.le_of_dvd (Nat.succ_pos j) h
    have := mem_range.mp hj
    omega
  rw [map_mul,map_pow,map_inv_of_unit_index hd,div_eq_mul_inv]

/-- The normalized p-adic integer scalar; denominators of all unit
parts are inverted in the p-adic integers. -/
def normalizedScalar (r : ℕ) (w : ℤ_[37]) : ℤ_[37] :=
  ((37 : ℕ) : ℤ_[37])^r + harmonicSeed w +
    ∑ a ∈ range r, ((37 : ℕ) : ℤ_[37])^(a+1)*unitH (9*37^(a+1)) w

private theorem map_37 : intToAlgCl 37 (37 : ℤ_[37]) = ((37 : ℕ) : PadicAlgCl 37) :=
  map_natCast _ _

theorem root_pow_37 {w : ℤ_[37]} (hw : w^9 = 1) : w^37 = w := by
  change w^(9*4+1)=w
  rw [pow_succ,pow_mul,hw,one_pow,one_mul]

private theorem mapped_power_harmonic (r : ℕ) (w : ℤ_[37]) (hw : w^9 = 1) :
    ((37 : ℕ) : PadicAlgCl 37)^r*fieldH (9*37^r) (intToAlgCl 37 w) =
      intToAlgCl 37 (harmonicSeed w + ∑ a ∈ range r, ((37 : ℕ) : ℤ_[37])^(a+1)*unitH (9*37^(a+1)) w) := by
  have hwp : (intToAlgCl 37 w)^37 = intToAlgCl 37 w := by
    rw [← map_pow,root_pow_37 hw]
  induction r with
  | zero => simp [map_harmonicSeed]
  | succ r ih =>
    have hdeg : 9*37^(r+1) = 37*(9*37^r) := by rw [pow_succ]; ring
    have hn : ((37 : ℕ) : PadicAlgCl 37) ≠ 0 := by norm_num
    have hscale : ((37 : ℕ) : PadicAlgCl 37)^(r+1)*((37 : ℕ) : PadicAlgCl 37)⁻¹ = ((37 : ℕ) : PadicAlgCl 37)^r := by
      rw [pow_succ,mul_assoc,mul_inv_cancel₀ hn,mul_one]
    have hstep (z : PadicAlgCl 37) : ((37 : ℕ) : PadicAlgCl 37)^(r+1)*
        (((37 : ℕ) : PadicAlgCl 37)⁻¹*z) = ((37 : ℕ) : PadicAlgCl 37)^r*z := by
      rw [← mul_assoc,hscale]
    rw [hdeg,fieldH_split (by decide : 0<37),hwp,mul_add,hstep,
      ih,sum_range_succ,← hdeg]
    simp [map_unitH,map_37]
    ring

theorem normalized_scalar_value (r : ℕ) (w : ℤ_[37]) (hw : w^9 = 1) :
    normalizedTargetValue 37 r (9*37^r) (intToAlgCl 37 w) =
      intToAlgCl 37 (normalizedScalar r w) := by
  rw [normalizedTargetValue,target_eval_eq_fieldH,mul_add,mul_one,mapped_power_harmonic _ _ hw]
  simp [normalizedScalar,map_37]
  ring

private theorem unitH_red (w : ℤ_[37]) (N : ℕ) :
    PadicInt.toZMod (unitH N w) =
      ∑ j ∈ (range (N+1)).filter (fun j => ¬37 ∣ j),
        (PadicInt.toZMod w)^j / (j : ZMod 37) := by
  rw [unitH,map_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := congrArg (PadicInt.toZMod (p := 37)) (padic_nat_mul_inv (mem_filter.mp hj).2)
  simp only [map_mul,map_natCast,map_one] at h
  rw [map_mul,map_pow,eq_inv_of_mul_eq_one_right h,div_eq_mul_inv]

private theorem unitH_first_red (i : Fin 9) :
    PadicInt.toZMod (unitH (9*37) (root i)) = 0 := by
  rw [unitH_red,root_red]
  have hlast : ((range (9*37+1)).filter (fun i => ¬37 ∣ i)) =
      (range (37*9)).filter (fun i => ¬37 ∣ i) := by
    ext j
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨h,hn⟩
      have hne : j ≠ 333 := fun e => hn (e.symm ▸ (by decide : 37 ∣ 333))
      exact ⟨by omega,hn⟩
    · rintro ⟨h,hn⟩
      exact ⟨by omega,hn⟩
  rw [hlast,sum_unit_blocks (by decide : 0<37) (dvd_refl 37) 9]
  have hfac (b : ℕ) : (∑ j ∈ range 9,
      (lifts i : ZMod 37)^(b+37*j) / ((b+37*j : ℕ) : ZMod 37)) =
      ((lifts i : ZMod 37)^b/(b : ZMod 37))*∑ j ∈ range 9, (lifts i : ZMod 37)^j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    simp only [pow_add,pow_mul,ZMod.pow_card,Nat.cast_add,Nat.cast_mul,
      CharP.cast_eq_zero (R := ZMod 37) 37,zero_mul,add_zero,div_eq_mul_inv]
    ring
  simp_rw [hfac]
  have hfilter : (range 37).filter (fun j => ¬37 ∣ j) = Ico 1 37 := by
    ext b
    rw [mem_filter,mem_range,mem_Ico]
    constructor
    · rintro ⟨hl,hd⟩
      exact ⟨Nat.pos_of_ne_zero (fun hz => hd (hz ▸ dvd_zero _)),hl⟩
    · rintro ⟨hpos,hl⟩
      exact ⟨hl,fun hd => (Nat.not_le_of_lt hl) (Nat.le_of_dvd hpos hd)⟩
  rw [hfilter,sum_Ico_eq_sum_range]
  fin_cases i <;> decide +kernel

/-- All nine actual critical scalar values have the indicated mod-37²
residue, uniformly for every exponent r ≥ 2, not merely for a test range. -/
theorem normalized_scalar_redPow (r : ℕ) (hr : 2≤r) (i : Fin 9) :
    PadicInt.toZModPow 2 (normalizedScalar r (root i)) =
      (seedValues i : ZMod (37^2)) := by
  have hd_const : (((37 : ℕ) : ℤ_[37])^2) ∣ ((37 : ℕ) : ℤ_[37])^r := pow_dvd_pow _ hr
  have hsum : (((37 : ℕ) : ℤ_[37])^2) ∣
      ∑ a ∈ range r, ((37 : ℕ) : ℤ_[37])^(a+1)*unitH (9*37^(a+1)) (root i) := by
    apply dvd_sum
    intro a ha
    cases a with
    | zero =>
      simp only [Nat.zero_add,pow_one]
      obtain ⟨z,hz⟩ := (red_zero_iff_dvd _).1 (unitH_first_red i)
      refine ⟨z,?_⟩
      rw [hz,pow_two,mul_assoc]
    | succ a =>
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2≤a.succ+1)) _
  rw [normalizedScalar,map_add,map_add,(redPow_zero_iff_dvd 2 _).2 hd_const,
    (redPow_zero_iff_dvd 2 _).2 hsum,zero_add,add_zero,harmonicSeed_redPow]

end Yamamura.Research.P37TowerScalar
