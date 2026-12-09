module

public import Yamamura.Research.RamifiedShallowPrecision
import all Yamamura.Research.RamifiedShallowPrecision
import all Yamamura.Research.SplitTowerScalar
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset
open scoped NNReal

namespace Yamamura.Research.RamifiedWildIdentity

open SplitTowerScalar SplitTowerFibers RamifiedSplitPadic RamifiedShallowPrecision
open RamifiedActualDifference RamifiedLayerIndex

variable {p : ℕ} [Fact p.Prime]
local notation "E" => PadicAlgCl p
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((p : ℕ) : E)

private theorem vp_pos : 0<v P := by
  rw [PadicAlgCl.valuation_p]
  exact one_div_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

private theorem wild_parameter_lt {z : E} (hz : z^p=1) :
    v (z-1)<1 := by
  by_cases h : z=1
  · simp [h]
  have hp : p.Prime := Fact.out
  have d := orderOf_dvd_of_pow_eq_one hz
  rcases (Nat.dvd_prime hp).mp d with hh|hh
  · exact False.elim (h (orderOf_eq_one_iff.mp hh))
  · have hprim : IsPrimitiveRoot z p := by
      simpa only [hh] using IsPrimitiveRoot.orderOf z
    exact (RamifiedPrimitiveParameter.valuation_primitive_parameter v hp hprim
      (vp_pos (p := p)) (vp_lt_one (p := p))).2.1

private theorem power_parameter_lt {z : E} (hv : v z≤1) (h : v (z-1)<1) (k : ℕ) :
    v (z^k-1)<1 := by
  rw [← geom_sum_mul, map_mul]
  have hb : v (∑ j ∈ range k,z^j)≤1 :=
    Valuation.map_sum_le v (fun j _ => pow_integral j hv)
  exact (mul_le_of_le_one_left' hb).trans_lt h

private theorem pair_wild_terms_lt (z : E) (hz : z^p=1) (b j : ℕ) (hb0 : 0<b) (hbp : b<p) :
    v (z^(b+p*j)/((b+p*j : ℕ):E) +
      z^((p-b)+p*j)/(((p-b)+p*j : ℕ):E)) < 1 := by
  let B := b+p*j
  let C := (p-b)+p*j
  have hB : ¬p∣B := by
    intro h
    have hb := (Nat.dvd_add_iff_left (dvd_mul_right p j)).mpr h
    have := Nat.le_of_dvd hb0 hb
    omega
  have hC : ¬p∣C := by
    intro h
    have hb : p∣p-b := (Nat.dvd_add_iff_left (dvd_mul_right p j)).mpr h
    have hh := Nat.le_of_dvd (by omega : 0<p-b) hb
    omega
  have hB0 : (B:E)≠0 := Nat.cast_ne_zero.mpr (fun he => hB (he.symm ▸ dvd_zero p))
  have hC0 : (C:E)≠0 := Nat.cast_ne_zero.mpr (fun he => hC (he.symm ▸ dvd_zero p))
  have hBC : B+C=p*(2*j+1) := by
    calc
      B+C = b+(p-b)+(p*j+p*j) := by dsimp [B,C]; ac_rfl
      _ = _ := by rw [Nat.add_sub_of_le hbp.le]; ring
  have hsum : (B:E)⁻¹+(C:E)⁻¹ = P*((2*j+1 : ℕ):E)/((B:E)*(C:E)) := by
    have hh : (B:E)+(C:E) = P*((2*j+1 : ℕ):E) := by
      rw [← Nat.cast_add,hBC,Nat.cast_mul]
    rw [← hh]
    field_simp
    ring
  have hc : v ((B:E)⁻¹+(C:E)⁻¹)<1 := by
    rw [hsum,map_div₀]
    simp only [map_mul,nat_unit B hB,nat_unit C hC,one_mul,div_one]
    exact (mul_le_of_le_one_right' (nat_integral _)).trans_lt (vp_lt_one (p := p))
  have ht := wild_parameter_lt hz
  have hv : v z≤1 := by
    have he := congrArg v hz
    rw [map_pow,map_one] at he
    exact ((pow_eq_one_iff_of_nonneg zero_le (Fact.out : p.Prime).ne_zero).mp he).le
  change v (z^B/(B:E)+z^C/(C:E)) < 1
  have he : z^B/(B:E)+z^C/(C:E) =
      ((z^B-1)/(B:E)+(z^C-1)/(C:E))+((B:E)⁻¹+(C:E)⁻¹) := by
    simp [div_eq_mul_inv]
    ring
  rw [he]
  apply Valuation.map_add_lt v _ hc
  apply Valuation.map_add_lt v
  · rw [map_div₀,nat_unit B hB,div_one]
    exact power_parameter_lt hv ht _
  · rw [map_div₀,nat_unit C hC,div_one]
    exact power_parameter_lt hv ht _

private theorem unit_layer_identity (hp3 : 3≤p) (m : ℕ) (z : E) (hz : z^p=1) :
    v (fieldUnits p (p*m) z)<1 := by
  have hp : p.Prime := Fact.out
  have hfilter : ((range (p*m+1)).filter (fun j => ¬p∣j)) =
      (range (p*m)).filter (fun j => ¬p∣j) := by
    ext j
    simp only [mem_filter,mem_range]
    have hm : p∣p*m := dvd_mul_right p m
    constructor
    · rintro ⟨hh,hn⟩
      have hne : j≠p*m := fun h => hn (h.symm ▸ hm)
      exact ⟨by omega,hn⟩
    · rintro ⟨hh,hn⟩
      exact ⟨by omega,hn⟩
  rw [fieldUnits,hfilter,sum_unit_blocks hp.pos (dvd_refl p) m]
  let T := (range p).filter (fun j => ¬p∣j)
  let f (b j : ℕ) := z^(b+p*j)/((b+p*j : ℕ):E)
  let g (b : ℕ) := ∑ j ∈ range m,f b j
  have hs (b : ℕ) (hb : b∈T) : 0<b ∧ b<p := by
    have hb' := mem_filter.mp hb
    exact ⟨Nat.pos_of_ne_zero (fun h => hb'.2 (h.symm ▸ dvd_zero p)),mem_range.mp hb'.1⟩
  have hm (b : ℕ) (hb : b∈T) : p-b ∈ T := by
    obtain ⟨hb0,hbp⟩ := hs b hb
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),?_⟩
    intro h
    have := Nat.le_of_dvd (by omega : 0<p-b) h
    omega
  have hi : ∑ b ∈ T,g (p-b) = ∑ b ∈ T,g b := by
    apply sum_bij (fun b _ => p-b)
    · exact hm
    · intro a ha b hb he
      have := (hs a ha).2
      have := (hs b hb).2
      omega
    · intro b hb
      exact ⟨p-b,hm b hb,by have := (hs b hb).2; omega⟩
    · simp
  have hd := Valuation.map_sum_lt' v (show (0:ℝ≥0)<1 from zero_lt_one)
    (s := T) (f := fun b => g b+g (p-b)) fun b hb => by
    unfold g
    rw [← sum_add_distrib]
    apply Valuation.map_sum_lt' v zero_lt_one
    exact fun j _ => pair_wild_terms_lt z hz b j (hs b hb).1 (hs b hb).2
  have h2 : v (2:E) = 1 := nat_unit 2 (fun h =>
    by have := Nat.le_of_dvd (by decide : 0<2) h; omega)
  rw [sum_add_distrib,hi,← two_mul,map_mul,h2,one_mul] at hd
  exact hd

private theorem scaled_harmonic_near_identity (hp3 : 3≤p) (m r : ℕ) (z : E)
    (hv : v z≤1) (hz : z^(p^r)=1) :
    v (P^r*harmonicValue (m*p^r) z - harmonicValue m (1:E)) < v P := by
  simp only [harmonic_eq]
  have hp : p.Prime := Fact.out
  induction r generalizing z with
  | zero =>
    have h : z=1 := by simpa using hz
    simp [h,vp_pos]
  | succ r ih =>
    have hdeg : m*p^(r+1)=p*(m*p^r) := by rw [pow_succ]; ring
    have ht : (z^p)^(p^r)=1 := by rw [← pow_mul,← pow_succ']; exact hz
    rw [hdeg,fieldH_split hp.pos,power_scale_add,add_sub_assoc]
    apply Valuation.map_add_lt v _ (ih (z^p) (pow_integral p hv) ht)
    rw [map_mul,map_pow]
    cases r with
    | zero =>
      have hh := unit_layer_identity hp3 m z (by simpa using hz)
      simp only [pow_zero,mul_one,Nat.zero_add,pow_one]
      exact mul_lt_of_lt_one_right (vp_pos (p := p)) hh
    | succ r =>
      have hle : (v P)^(r+1+1)*v (fieldUnits p (p*(m*p^(r+1))) z)≤(v P)^2 := by
        apply (mul_le_of_le_one_right' (unit_intermediate _ _ hv)).trans
        exact pow_le_pow_of_le_one zero_le (vp_lt_one (p := p)).le (by omega)
      exact hle.trans_lt (by rw [pow_two]; exact mul_lt_of_lt_one_right vp_pos vp_lt_one)

/-- A pure wild fiber agrees strictly beyond its first p-adic digit.
This retains the normalized unit even when the identity seed vanishes
to valuation exactly one. -/
theorem normalized_critical_near_identity (hp3 : 3≤p) (m r : ℕ) (hr : 2≤r)
    (z : E) (hv : v z≤1) (hz : z^(p^r)=1) :
    v (normalizedTargetValue p r (m*p^r) z - harmonicValue m (1:E)) < v P := by
  rw [normalizedTargetValue,SplitTowerScalar.target_eval,← harmonic_eq,mul_add,mul_one,add_sub_assoc]
  apply Valuation.map_add_lt v _ (scaled_harmonic_near_identity hp3 m r z hv hz)
  rw [map_pow]
  have hh := pow_le_pow_of_le_one zero_le (vp_lt_one (p := p)).le hr
  exact hh.trans_lt (by rw [pow_two]; exact mul_lt_of_lt_one_right vp_pos vp_lt_one)

end Yamamura.Research.RamifiedWildIdentity
