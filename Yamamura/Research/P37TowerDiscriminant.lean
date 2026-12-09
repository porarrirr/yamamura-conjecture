module

public import Yamamura.Research.P37TowerOrbit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset
open scoped Yamamura.Research.P37SplitSeed NNReal

namespace Yamamura.Research.P37TowerDiscriminant

open P37SplitSeed P37TowerRootValues P37CriticalGeometry P37TowerOrbit
open RamifiedActualDifference RamifiedSplitPadic

local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => (((37 : ℕ) : E))

def degree (r : ℕ) : ℕ := 9*37^r

def normalizedPoly (r : ℕ) : ℚ[X] :=
  C ((37 : ℚ)^r)*(Yamamura.truncatedLog (degree r))

def criticalResultant (r : ℕ) : ℚ :=
  resultant (geom ℚ (degree r)) (normalizedPoly r) (degree r-1) (degree r)

private theorem hN (r : ℕ) : 2≤degree r := by
  unfold degree
  have hh : 0 < (37:ℕ)^r := by positivity
  omega

private theorem geom_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) (N : ℕ) :
    (geom K N).map φ = geom L N := by
  simp [geom,Polynomial.map_sum,Polynomial.map_pow]

theorem resultant_valuation (r : ℕ) (hr : 2≤r) :
    v ((criticalResultant r : ℚ) : E) = (v P)^(37^r) := by
  let N := degree r
  let φ := Rat.castHom E
  have h0 : 0<N := by have := hN r; dsimp [N] at *; omega
  have hsplit : (geom E N).Splits := IsAlgClosed.splits _
  have hdeg : ((normalizedPoly r).map φ).natDegree ≤ N := by
    rw [natDegree_map_eq_of_injective φ.injective,normalizedPoly,
      natDegree_C_mul (by positivity),target_natDegree (hN r)]
  change v (φ (resultant (geom ℚ N) (normalizedPoly r) (N-1) N)) = _
  rw [← resultant_map_map,geom_map,← geom_natDegree (K := E) h0,
    resultant_eq_prod_eval _ _ _ hdeg hsplit,(geom_monic (K := E) h0).leadingCoeff,one_pow,one_mul]
  have heval : ((normalizedPoly r).map φ).eval = normalizedTargetValue 37 r N := by
    funext z
    simp [normalizedTargetValue,normalizedPoly,φ,N]
  rw [heval]
  exact normalized_critical_product_valuation r hr

private theorem resultant_formula (r : ℕ) :
    criticalResultant r =
      ((37 : ℚ)^r)^(degree r-1) * ((-1 : ℚ)^((degree r-1)*degree r) *
        ((-1 : ℚ)^(degree r*(degree r-1)/2) *
          ((degree r : ℚ)⁻¹*(Yamamura.truncatedLog (degree r)).discr))) := by
  let N := degree r
  have hpos : 0 < (Yamamura.truncatedLog N).degree := by
    rw [← natDegree_pos_iff_degree_pos,target_natDegree (hN r)]
    have := hN r
    omega
  have he := resultant_deriv hpos
  rw [target_natDegree (hN r),target_derivative,target_leadingCoeff (hN r)] at he
  rw [criticalResultant,normalizedPoly,resultant_C_mul_right,resultant_comm,he]
  ring

private theorem rational_value_pow (a : ℚ) (ha : a ≠ 0) :
    ∃ z : ℤ, v (a : E) = (v P)^z := by
  have ha' : (a : ℚ_[37]) ≠ 0 := by exact_mod_cast ha
  refine ⟨Padic.valuation (a : ℚ_[37]), ?_⟩
  have hc : (a : E) = ((a : ℚ_[37]) : E) := by
    change Rat.castHom E a = ((algebraMap ℚ_[37] E).comp (Rat.castHom ℚ_[37])) a
    congr 1
  apply NNReal.eq
  rw [hc,PadicAlgCl.valuation_coe,PadicAlgCl.norm_extends,
    Padic.norm_eq_zpow_neg_valuation ha',PadicAlgCl.valuation_p]
  simp [one_div,zpow_neg]

theorem vp_pos : 0 < v P := by rw [PadicAlgCl.valuation_p]; norm_num

private theorem vdegree (r : ℕ) : v ((degree r : ℕ) : E) = (v P)^r := by
  have hv9 : v ((9 : ℕ) : E) = 1 := by
    rw [←map_natCast (intToAlgCl 37)]
    exact vint_unit (isUnit_of_red_ne_zero (by rw [map_natCast]; decide +kernel))
  rw [degree,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,hv9,one_mul]

/-- Exact 37-adic valuation of the rational discriminant, written in
multiplicative form. The exponent is allowed to be negative. -/
theorem discriminant_valuation (r : ℕ) (hr : 2≤r) :
    v (((Yamamura.truncatedLog (degree r)).discr : ℚ) : E) =
      (v P)^(((37^r : ℕ) : ℤ)-((r*(degree r-1) : ℕ) : ℤ)+(r : ℤ)) := by
  let N := degree r
  let u : ℚ := ((37 : ℚ)^r)^(N-1) * ((-1 : ℚ)^((N-1)*N) *
      ((-1 : ℚ)^(N*(N-1)/2) * ((N : ℚ)⁻¹*(Yamamura.truncatedLog N).discr)))
  let Δ : ℚ := (Yamamura.truncatedLog N).discr
  have hformula := congrArg (fun a : ℚ => v (a : E)) (show criticalResultant r = u from resultant_formula r)
  change v (criticalResultant r : E) = v (u : E) at hformula
  unfold u at hformula
  push_cast at hformula
  simp only [map_mul,map_pow,Valuation.map_neg,map_one,one_pow,one_mul,map_inv₀] at hformula
  have hvN : v (N : E) = (v P)^r := vdegree r
  rw [hvN,show (37:E)=P by norm_num] at hformula
  have he := (resultant_valuation r hr).symm.trans hformula
  have hmul : (v P)^(r*(N-1)) = ((v P)^r)^(N-1) := pow_mul _ _ _
  rw [← hmul,← mul_assoc] at he
  let a : ℤ := ((r*(N-1) : ℕ) : ℤ)-(r : ℤ)
  have ha : (v P)^a = (v P)^(r*(N-1))*((v P)^r)⁻¹ := by
    change (v P)^(((r*(N-1) : ℕ):ℤ)-(r:ℤ)) = _
    rw [zpow_sub₀ vp_pos.ne',zpow_natCast,zpow_natCast,div_eq_mul_inv]
  rw [← ha,← zpow_natCast] at he
  change v (Δ : E) = (v P)^(((37^r : ℕ) : ℤ)-((r*(N-1) : ℕ) : ℤ)+(r : ℤ))
  apply mul_left_cancel₀ (zpow_ne_zero _ vp_pos.ne' : (v P)^a ≠ 0)
  rw [← he,← zpow_add₀ vp_pos.ne']
  have ha' : a+(((37^r : ℕ) : ℤ)-((r*(N-1) : ℕ) : ℤ)+(r:ℤ)) = ((37^r : ℕ) : ℤ) := by
    change ((r*(N-1) : ℕ) : ℤ)-(r:ℤ)+
      (((37^r : ℕ) : ℤ)-((r*(N-1) : ℕ):ℤ)+(r:ℤ)) = _
    ring
  rw [ha']

/-- An unconditional infinite family of rational nonsquare discriminants
for the fixed target polynomial. No concrete discriminant is materialized. -/
theorem tower_discr_nonsquare (k : ℕ) (hk : 0<k) :
    ¬ IsSquare ((Yamamura.truncatedLog (9*37^(2*k))).discr) := by
  let r := 2*k
  let N := degree r
  have hr : 2≤r := by dsimp [r]; omega
  change ¬ IsSquare ((Yamamura.truncatedLog N).discr)
  rintro ⟨x,hx⟩
  have hv := discriminant_valuation r hr
  rw [hx] at hv
  push_cast at hv
  rw [map_mul] at hv
  by_cases h0 : x=0
  · rw [h0,Rat.cast_zero,map_zero,zero_mul] at hv
    exact (zpow_ne_zero _ vp_pos.ne') hv.symm
  · obtain ⟨z,hz⟩ := rational_value_pow x h0
    rw [hz,← zpow_add₀ vp_pos.ne'] at hv
    have he := zpow_right_injective₀ vp_pos vp_lt_one.ne hv
    change z+z = ((37^r : ℕ) : ℤ)-((r*(N-1) : ℕ) : ℤ)+(r : ℤ) at he
    have hodd : Odd (37^r) := (by decide : Odd (37:ℕ)).pow
    obtain ⟨m,hm⟩ := hodd
    have hrprod : r*(N-1)=2*(k*(N-1)) := by dsimp [r]; ring
    have hrc : r = 2*k := rfl
    rw [hm,hrprod,hrc] at he
    push_cast at he
    omega

end Yamamura.Research.P37TowerDiscriminant
