module

public import Yamamura.Research.SplitTowerOrbit
import all Yamamura.Research.RamifiedSplitPadic
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset
open scoped NNReal

namespace Yamamura.Research.SplitTowerDiscriminant

open P37SplitSeed P37CriticalGeometry SplitTowerOrbit RamifiedActualDifference RamifiedSplitPadic

variable {p m : ℕ} [Fact p.Prime] (S : Seed p m)

local notation "E" => (PadicAlgCl p)
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((p : ℕ) : E)

def normalizedPoly (p m r : ℕ) : ℚ[X] :=
  C ((p : ℚ)^r)*(Yamamura.truncatedLog (m*p^r))

def criticalResultant (p m r : ℕ) : ℚ :=
  resultant (geom ℚ (m*p^r)) (normalizedPoly p m r) (m*p^r-1) (m*p^r)

include S in
theorem degree_ge_two (r : ℕ) (hr : 2≤r) : 2≤m*p^r := by
  have hp : 2≤p := (Fact.out : p.Prime).two_le
  have hpow : p≤p^r := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<p) (by omega : 1≤r)
  have hm : 1≤m := S.positive
  exact (hp.trans hpow).trans (by
    simpa only [one_mul] using Nat.mul_le_mul_right (p^r) hm)

theorem geom_map {K L : Type*} [Field K] [Field L] (φ : K →+* L) (N : ℕ) :
    (geom K N).map φ = geom L N := by
  simp [geom,Polynomial.map_sum,Polynomial.map_pow]

theorem resultant_valuation (hp3 : 3≤p) (r : ℕ) (hr : 2≤r) :
    v ((criticalResultant p m r : ℚ) : E) = (v P)^(exceptionalCount S*p^r) := by
  let N := m*p^r
  let φ := Rat.castHom E
  have h2 := degree_ge_two S r hr
  have h0 : 0<N := by dsimp [N]; omega
  have hsplit : (geom E N).Splits := IsAlgClosed.splits _
  have hdeg : ((normalizedPoly p m r).map φ).natDegree ≤ N := by
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [natDegree_map_eq_of_injective φ.injective,normalizedPoly,
      natDegree_C_mul (pow_ne_zero _ hp),target_natDegree h2]
  change v (φ (resultant (geom ℚ N) (normalizedPoly p m r) (N-1) N)) = _
  rw [← resultant_map_map,geom_map,← geom_natDegree (K := E) h0,
    resultant_eq_prod_eval _ _ _ hdeg hsplit,(geom_monic (K := E) h0).leadingCoeff,one_pow,one_mul]
  have heval : ((normalizedPoly p m r).map φ).eval = normalizedTargetValue p r N := by
    funext z
    simp [normalizedTargetValue,normalizedPoly,φ,N]
  rw [heval]
  exact critical_product_valuation S hp3 r hr

omit [Fact p.Prime] in
theorem resultant_formula_of_degree (r : ℕ) (h2 : 2≤m*p^r) :
    let N := m*p^r
    criticalResultant p m r =
      ((p : ℚ)^r)^(N-1) * ((-1 : ℚ)^((N-1)*N) *
        ((-1 : ℚ)^(N*(N-1)/2) * ((N : ℚ)⁻¹*(Yamamura.truncatedLog N).discr))) := by
  dsimp only
  let N := m*p^r
  have hpos : 0 < (Yamamura.truncatedLog N).degree := by
    rw [← natDegree_pos_iff_degree_pos,target_natDegree h2]
    omega
  have he := resultant_deriv hpos
  rw [target_natDegree h2,target_derivative,target_leadingCoeff h2] at he
  rw [criticalResultant,normalizedPoly,resultant_C_mul_right,resultant_comm,he]
  ring

include S in
theorem resultant_formula (r : ℕ) (hr : 2≤r) :
    let N := m*p^r
    criticalResultant p m r =
      ((p : ℚ)^r)^(N-1) * ((-1 : ℚ)^((N-1)*N) *
        ((-1 : ℚ)^(N*(N-1)/2) * ((N : ℚ)⁻¹*(Yamamura.truncatedLog N).discr))) :=
  resultant_formula_of_degree r (degree_ge_two S r hr)

private theorem vp_pos : 0<v P := by
  rw [PadicAlgCl.valuation_p]
  have hp : (0:ℝ≥0)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact one_div_pos.mpr hp

include S in
private theorem vdegree (r : ℕ) : v ((m*p^r : ℕ) : E) = (v P)^r := by
  have hv : v (m : E)=1 := by
    rw [← map_natCast (intToAlgCl p)]
    apply NNReal.eq
    rw [PadicAlgCl.valuation_coe]
    have h : ‖((m : ℚ_[p]) : E)‖=1 := by
      rw [PadicAlgCl.norm_extends]
      exact PadicInt.norm_natCast_eq_one_iff.mpr
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
          (fun hd => (Nat.not_le_of_lt S.lt) (Nat.le_of_dvd S.positive hd)))
    exact h
  rw [Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,hv,one_mul]

/-- Exact discriminant valuation for any fully split shallow seed. -/
theorem discriminant_valuation (hp3 : 3≤p) (r : ℕ) (hr : 2≤r) :
    let N := m*p^r
    v (((Yamamura.truncatedLog N).discr : ℚ) : E) =
      (v P)^(((exceptionalCount S*p^r : ℕ) : ℤ)-((r*(N-1) : ℕ) : ℤ)+(r : ℤ)) := by
  dsimp only
  let N := m*p^r
  let u : ℚ := ((p : ℚ)^r)^(N-1) * ((-1 : ℚ)^((N-1)*N) *
      ((-1 : ℚ)^(N*(N-1)/2) * ((N : ℚ)⁻¹*(Yamamura.truncatedLog N).discr)))
  let Δ : ℚ := (Yamamura.truncatedLog N).discr
  have hformula := congrArg (fun a : ℚ => v (a : E))
    (show criticalResultant p m r = u from resultant_formula S r hr)
  change v (criticalResultant p m r : E) = v (u : E) at hformula
  unfold u at hformula
  push_cast at hformula
  simp only [map_mul,map_pow,Valuation.map_neg,map_one,one_pow,one_mul,map_inv₀] at hformula
  have hvN : v (N : E) = (v P)^r := vdegree S r
  rw [hvN] at hformula
  have he := (resultant_valuation S hp3 r hr).symm.trans hformula
  have hmul : (v P)^(r*(N-1)) = ((v P)^r)^(N-1) := pow_mul _ _ _
  rw [← hmul,← mul_assoc] at he
  let a : ℤ := ((r*(N-1) : ℕ) : ℤ)-(r : ℤ)
  have ha : (v P)^a = (v P)^(r*(N-1))*((v P)^r)⁻¹ := by
    change (v P)^(((r*(N-1) : ℕ):ℤ)-(r:ℤ)) = _
    rw [zpow_sub₀ (vp_pos (p := p)).ne',zpow_natCast,zpow_natCast,div_eq_mul_inv]
  rw [← ha,← zpow_natCast] at he
  change v (Δ : E) = (v P)^(((exceptionalCount S*p^r : ℕ) : ℤ)-((r*(N-1) : ℕ) : ℤ)+(r : ℤ))
  apply mul_left_cancel₀ (zpow_ne_zero _ (vp_pos (p := p)).ne' : (v P)^a ≠ 0)
  rw [← he,← zpow_add₀ (vp_pos (p := p)).ne']
  have ha' : a+(((exceptionalCount S*p^r : ℕ) : ℤ)-((r*(N-1) : ℕ) : ℤ)+(r:ℤ)) =
      ((exceptionalCount S*p^r : ℕ) : ℤ) := by
    change ((r*(N-1) : ℕ) : ℤ)-(r:ℤ)+
      (((exceptionalCount S*p^r : ℕ) : ℤ)-((r*(N-1) : ℕ):ℤ)+(r:ℤ)) = _
    ring
  rw [ha']

private theorem rational_value_pow (a : ℚ) (ha : a≠0) :
    ∃ z : ℤ, v (a : E) = (v P)^z := by
  have ha' : (a : ℚ_[p]) ≠ 0 := by exact_mod_cast ha
  refine ⟨Padic.valuation (a : ℚ_[p]),?_⟩
  have hc : (a : E) = ((a : ℚ_[p]) : E) := by
    change Rat.castHom E a = ((algebraMap ℚ_[p] E).comp (Rat.castHom ℚ_[p])) a
    congr 1
  apply NNReal.eq
  rw [hc,PadicAlgCl.valuation_coe,PadicAlgCl.norm_extends,
    Padic.norm_eq_zpow_neg_valuation ha',PadicAlgCl.valuation_p]
  simp [one_div,zpow_neg]

/-- The parity criterion for the whole split tower, with no
degree-dependent product computation. -/
theorem nonsquare_of_even_exponent_odd_exceptional (hp3 : 3≤p) (k : ℕ)
    (hk : 0<k) (hodd : Odd (exceptionalCount S)) :
    ¬ IsSquare ((Yamamura.truncatedLog (m*p^(2*k))).discr) := by
  let r := 2*k
  let N := m*p^r
  have hr : 2≤r := by dsimp [r]; omega
  change ¬ IsSquare ((Yamamura.truncatedLog N).discr)
  rintro ⟨x,hx⟩
  have hv := discriminant_valuation S hp3 r hr
  dsimp only at hv
  rw [hx] at hv
  push_cast at hv
  rw [map_mul] at hv
  by_cases h0 : x=0
  · rw [h0,Rat.cast_zero,map_zero,zero_mul] at hv
    exact (zpow_ne_zero _ (vp_pos (p := p)).ne') hv.symm
  · obtain ⟨z,hz⟩ := rational_value_pow (p := p) x h0
    rw [hz,← zpow_add₀ (vp_pos (p := p)).ne'] at hv
    have he := zpow_right_injective₀ (vp_pos (p := p)) (SplitTowerFibers.vp_lt_one (p := p)).ne hv
    change z+z = ((exceptionalCount S*p^r : ℕ):ℤ)-((r*(N-1) : ℕ):ℤ)+(r:ℤ) at he
    have hop : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨a,ha⟩ := hodd.mul (hop.pow (n := r))
    have hrprod : r*(N-1)=2*(k*(N-1)) := by dsimp [r]; ring
    have hrc : r=2*k := rfl
    rw [ha,hrprod,hrc] at he
    push_cast at he
    omega

end Yamamura.Research.SplitTowerDiscriminant
