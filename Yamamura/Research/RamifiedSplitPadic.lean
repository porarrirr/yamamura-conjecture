module

public import Yamamura.Research.RamifiedActualDifference
public import Yamamura.Research.RamifiedPrimitiveParameter
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial
open scoped NNReal

namespace Yamamura.Research.RamifiedSplitPadic

open RamifiedActualDifference RamifiedTaylorValuation

variable (p : ℕ) [Fact p.Prime]

/-- The coefficient-ring embedding for split prime-to-p critical roots. -/
def intToAlgCl : ℤ_[p] →+* PadicAlgCl p :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

private theorem intToAlgCl_integral (a : ℤ_[p]) :
    Valued.v (intToAlgCl p a) ≤ (1 : ℝ≥0) := by
  rw [PadicAlgCl.valuation_def]
  change ‖((a : ℚ_[p]) : PadicAlgCl p)‖₊ ≤ 1
  have h : ‖((a : ℚ_[p]) : PadicAlgCl p)‖ ≤ 1 := by
    rw [PadicAlgCl.norm_extends]
    exact a.property
  exact_mod_cast h

private theorem residue_zero_iff (a : ℤ_[p]) :
    IsLocalRing.residue ℤ_[p] a = 0 ↔ PadicInt.toZMod a = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ← PadicInt.ker_toZMod, RingHom.mem_ker]

private theorem toZMod_ne_zero_isUnit {a : ℤ_[p]} (ha : PadicInt.toZMod a ≠ 0) : IsUnit a :=
  (IsLocalRing.residue_ne_zero_iff_isUnit a).mp (mt (residue_zero_iff p a).mp ha)

private theorem exists_padic_unit_reciprocal :
    ∃ f : ℕ → ℤ_[p], ∀ j, ¬p ∣ j → (j : ℤ_[p])*f j = 1 := by
  classical
  have hinv (j : ℕ) (hj : ¬p ∣ j) : ∃ x : ℤ_[p], (j : ℤ_[p])*x = 1 := by
    have hz : PadicInt.toZMod (j : ℤ_[p]) ≠ 0 := by
      rw [map_natCast,ne_eq,CharP.cast_eq_zero_iff (ZMod p) p]
      exact hj
    obtain ⟨u,hu⟩ := toZMod_ne_zero_isUnit p hz
    exact ⟨(↑u⁻¹ : ℤ_[p]),by rw [← hu,Units.mul_inv]⟩
  refine ⟨fun j => if hj : ¬p ∣ j then (hinv j hj).choose else 0, ?_⟩
  intro j hj
  change (j : ℤ_[p]) * (if h : ¬p ∣ j then (hinv j h).choose else 0) = 1
  rw [dite_eq_left hj]
  exact (hinv j hj).choose_spec

private theorem algCl_valuation_of_base (a : ℚ_[p]) :
    Valued.v (a : PadicAlgCl p) = 0 ∨
    ∃ z : ℤ, Valued.v (a : PadicAlgCl p) = (Valued.v (p : PadicAlgCl p) : ℝ≥0)^z := by
  by_cases ha : a = 0
  · left; simp [ha]
  · right
    refine ⟨Padic.valuation a, ?_⟩
    apply NNReal.eq
    rw [PadicAlgCl.valuation_coe, PadicAlgCl.norm_extends,
      Padic.norm_eq_zpow_neg_valuation ha, PadicAlgCl.valuation_p]
    simp [one_div, zpow_neg]

private theorem normalized_base_image (a : ℤ_[p]) (scale N : ℕ) :
    normalizedTargetValue p scale N (intToAlgCl p a) =
      (normalizedTargetValue (E := ℚ_[p]) p scale N (a : ℚ_[p]) : PadicAlgCl p) := by
  let g := algebraMap ℚ_[p] (PadicAlgCl p)
  have hg : Rat.castHom (PadicAlgCl p) = g.comp (Rat.castHom ℚ_[p]) :=
    Subsingleton.elim _ _
  rw [normalizedTargetValue,normalizedTargetValue,intToAlgCl,RingHom.comp_apply]
  change (p : PadicAlgCl p)^scale *
      ((Yamamura.truncatedLog N).map (Rat.castHom (PadicAlgCl p))).eval (g (a : ℚ_[p])) =
    g ((p : ℚ_[p])^scale * ((Yamamura.truncatedLog N).map (Rat.castHom ℚ_[p])).eval (a : ℚ_[p]))
  rw [map_mul,map_pow,map_natCast,hg, ← Polynomial.map_map,eval_map_apply]

set_option maxHeartbeats 1600000 in
/-- Concrete p-adic specialization for prime-to-p roots already split
over the base field. Only their root equation and nonidentity residue
are inputs. The ramified parameter is obtained from primitivity. -/
theorem valuation_split_padic_difference (h3 : 3 ≤ p)
    (n e d h : ℕ) (w : ℤ_[p]) (t : PadicAlgCl p)
    (hw : w^n = 1) (hw0 : PadicInt.toZMod w ≠ 0) (hw1 : PadicInt.toZMod w ≠ 1)
    (hn : ¬ p ∣ n) (ht : IsPrimitiveRoot t (p^(h+1))) :
    let v : Valuation (PadicAlgCl p) ℝ≥0 := Valued.v
    let N := n*p^(d+(h+1))
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ k < p-1 ∧
      v (normalizedTargetValue p (e+d+(h+1)) N (intToAlgCl p w*t) -
         normalizedTargetValue p (e+d+(h+1)) N (intToAlgCl p w)) =
          (v (p : PadicAlgCl p))^(e+2*d+2)*(v (t^(p^h)-1))^k ∧
      k = RamifiedCubicCutoff.cutoffIndex p (PadicInt.toZMod w) ∧
      v (normalizedTargetValue p (e+d+(h+1)) N (intToAlgCl p w*t)) =
        max (v (normalizedTargetValue p (e+d+(h+1)) N (intToAlgCl p w)))
          ((v (p : PadicAlgCl p))^(e+2*d+2)*(v (t^(p^h)-1))^k) := by
  let v : Valuation (PadicAlgCl p) ℝ≥0 := Valued.v
  have hp : p.Prime := Fact.out
  have hpn : (0 : ℝ≥0) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ≥0) < p := by exact_mod_cast hp.one_lt
  have hpv0 : 0 < v (p : PadicAlgCl p) := by
    rw [PadicAlgCl.valuation_p]
    exact one_div_pos.mpr hpn
  have hpv1 : v (p : PadicAlgCl p) < 1 := by
    rw [PadicAlgCl.valuation_p]
    exact (div_lt_one₀ hpn).mpr hp1
  have hdivisor : p^h ∣ p^(h+1) := pow_dvd_pow _ (Nat.le_succ _)
  have htμ := ht.pow_of_dvd (pow_ne_zero _ hp.ne_zero) hdivisor
  rw [pow_succ,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at htμ
  obtain ⟨h0,h1,hpv⟩ := RamifiedPrimitiveParameter.valuation_primitive_parameter v hp htμ hpv0 hpv1
  have hr (a : ℕ) : PadicInt.toZMod (w^(p^a)) = PadicInt.toZMod w := by
    rw [map_pow,ZMod.pow_card_pow]
  have hur : PadicInt.toZMod (w^(p^(h+1))) ≠ 1 := by rwa [hr]
  have hu1 : IsUnit (1-w^(p^(h+1))) := by
    apply toZMod_ne_zero_isUnit p
    rw [map_sub,map_one]
    exact sub_ne_zero.mpr hur.symm
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff (ZMod p) p]
    exact hn
  obtain ⟨f,hf⟩ := exists_padic_unit_reciprocal p
  have hmaps := local_residue_bounds v (intToAlgCl p) (p : ℤ_[p])
    PadicInt.maximalIdeal_eq_span_p (intToAlgCl_integral p)
  have hz (a : ℤ_[p]) (ha : PadicInt.toZMod a = 0) :
      v (intToAlgCl p a) ≤ v (p : PadicAlgCl p) := by
    rw [← map_natCast (intToAlgCl p)]
    exact hmaps.1 a ((residue_zero_iff p a).mpr ha)
  have hunit (a : ℤ_[p]) (ha : PadicInt.toZMod a ≠ 0) :
      v (intToAlgCl p a) = 1 :=
    hmaps.2 a (mt (residue_zero_iff p a).mp ha)
  obtain ⟨k,hk1,hk3,hkp,hval,hidx,hvalue⟩ :=
    valuation_actual_critical_difference v (intToAlgCl p) PadicInt.toZMod hp h3 n e d h w t
      hw ht.pow_eq_one hu1 hur (by rwa [hr]) (by rwa [hr]) hn0 h0 h1 hpv f hf
      (intToAlgCl_integral p) hz hunit
  refine ⟨k,hk1,hk3,hkp,hval,hidx,hvalue ?_⟩
  rw [normalized_base_image]
  exact algCl_valuation_of_base p _

end Yamamura.Research.RamifiedSplitPadic
