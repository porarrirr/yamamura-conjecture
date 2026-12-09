module

public import Yamamura.Research.SplitTowerFibers
import all Yamamura.Research.SplitTowerScalar
import all Yamamura.Research.RamifiedSplitPadic

public noncomputable section

open Polynomial Finset
open scoped NNReal

namespace Yamamura.Research.RamifiedShallowPrecision

open P37SplitSeed SplitTowerScalar SplitTowerFibers RamifiedSplitPadic
open RamifiedActualDifference RamifiedLayerIndex

variable {p : ℕ} [Fact p.Prime]
local notation "E" => (PadicAlgCl p)
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((p : ℕ) : E)

private theorem nat_integral (j : ℕ) : v (j : E) ≤ 1 := by
  rw [← map_natCast (intToAlgCl p)]
  exact intToAlgCl_integral p _

private theorem nat_unit (j : ℕ) (hj : ¬p∣j) : v (j : E)=1 := by
  rw [← map_natCast (intToAlgCl p)]
  apply SplitTowerFibers.vint_unit
  apply isUnit_of_red_ne_zero
  rw [map_natCast,ne_eq,CharP.cast_eq_zero_iff (ZMod p) p]
  exact hj

private theorem unit_intermediate (N : ℕ) (z : E) (hz : v z≤1) :
    v (fieldUnits p N z) ≤ 1 := by
  unfold fieldUnits
  apply Valuation.map_sum_le v
  intro j hj
  rw [map_div₀,map_pow,nat_unit j (mem_filter.mp hj).2,div_one]
  exact pow_le_one₀ zero_le hz

private theorem first_layer_divisible (m : ℕ) (z : E)
    (hz : v z≤1) (hzm : (z^p)^m=1) (hzn : z^p≠1) :
    v (fieldUnits p (p*m) z) ≤ v P := by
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
  apply Valuation.map_sum_le v
  intro b hb
  have hnb := (mem_filter.mp hb).2
  have hzsum : ∑ j ∈ range m, (z^p)^j = 0 := by
    have hh := geom_sum_mul (z^p) m
    rw [hzm,sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hzn)
  have hvanish : (∑ j ∈ range m, z^(b+p*j)/(b : E)) = 0 := by
    simp only [pow_add,pow_mul,div_eq_mul_inv]
    calc
      _ = (z^b*(b:E)⁻¹) * ∑ j ∈ range m, (z^p)^j := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        ring
      _ = 0 := by rw [hzsum,mul_zero]
  rw [← sub_zero (∑ j ∈ range m, z^(b+p*j)/((b+p*j : ℕ) : E)),← hvanish,← sum_sub_distrib]
  apply Valuation.map_sum_le v
  intro j hj
  have hc : ¬ p ∣ b+p*j := by
    intro h
    exact hnb ((Nat.dvd_add_iff_left (dvd_mul_right p j)).mpr h)
  have hbz : (b : E) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (fun h => hnb (h.symm ▸ dvd_zero p))
  have hcz : ((b+p*j : ℕ):E) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (fun h => hc (h.symm ▸ dvd_zero p))
  have he : z^(b+p*j)/((b+p*j : ℕ):E) - z^(b+p*j)/(b:E) =
      -z^(b+p*j)*P*(j:E)/(((b+p*j : ℕ):E)*(b:E)) := by
    push_cast
    push_cast at hcz
    field_simp
    ring
  rw [he,map_div₀]
  simp only [map_mul,Valuation.map_neg,map_pow,nat_unit _ hc,nat_unit _ hnb,one_mul,div_one]
  calc
    _ ≤ v z^(b+p*j)*v P := mul_le_of_le_one_right' (nat_integral j)
    _ ≤ 1*v P := mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hz) zero_le
    _ = _ := one_mul _

private theorem pow_integral (a : ℕ) {z : E} (hz : v z≤1) : v (z^a)≤1 := by
  rw [map_pow]
  exact pow_le_one₀ zero_le hz

private theorem power_scale_add (r : ℕ) (H A : E) :
    P^(r+1)*(A+P⁻¹*H) = P^(r+1)*A+P^r*H := by
  have hp : P≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [mul_add,pow_succ]
  field_simp

/-- Harmonic sum without the constant term. -/
def harmonicValue (m : ℕ) (z : E) : E :=
  ∑ j ∈ range (m+1), z^j/(j:E)

private theorem harmonic_eq (m : ℕ) (z : E) : harmonicValue m z = fieldH m z := rfl

/-- The all-depth comparison does not require a root to lie in Q_p.
The first p-unit layer cancels by a geometric sum over the prime-to-p
root, and all deeper layers already have the required precision. -/
theorem scaled_harmonic_near_nonidentity (m r : ℕ) (z : E) (hz : v z≤1)
    (hzm : (z^(p^r))^m=1) (hzn : z^(p^r)≠1) :
    v (P^r*harmonicValue (m*p^r) z - harmonicValue m (z^(p^r))) ≤ (v P)^2 := by
  simp only [harmonic_eq]
  have hp : p.Prime := Fact.out
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    have hdeg : m*p^(r+1)=p*(m*p^r) := by rw [pow_succ]; ring
    have ht : z^(p^(r+1))=(z^p)^(p^r) := by rw [← pow_mul,pow_succ']
    rw [hdeg,fieldH_split hp.pos,power_scale_add,ht,add_sub_assoc]
    apply (Valuation.map_add v _ _).trans
    apply max_le
    · rw [map_mul,map_pow]
      cases r with
      | zero =>
        have hdeg' : p*(m*p^0)=p*m := by simp
        rw [hdeg',Nat.zero_add,pow_one,pow_two]
        exact mul_le_mul_of_nonneg_left (first_layer_divisible m z hz
          (by simpa using hzm) (by simpa using hzn)) zero_le
      | succ r =>
        apply (mul_le_of_le_one_right' (unit_intermediate _ z hz)).trans
        exact pow_le_pow_of_le_one zero_le (vp_lt_one (p := p)).le (by omega)
    · exact ih (z^p) (pow_integral p hz) (ht ▸ hzm) (ht ▸ hzn)

/-- Identity fibers retain the first digit, without a split-root assumption. -/
theorem scaled_harmonic_near (m r : ℕ) (z : E) (hz : v z≤1) :
    v (P^r*harmonicValue (m*p^r) z - harmonicValue m (z^(p^r))) ≤ v P := by
  simp only [harmonic_eq]
  have hp : p.Prime := Fact.out
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    have hdeg : m*p^(r+1)=p*(m*p^r) := by rw [pow_succ]; ring
    have ht : z^(p^(r+1))=(z^p)^(p^r) := by rw [← pow_mul,pow_succ']
    rw [hdeg,fieldH_split hp.pos,power_scale_add,ht,add_sub_assoc]
    apply (Valuation.map_add v _ _).trans
    apply max_le
    · rw [map_mul,map_pow]
      apply (mul_le_of_le_one_right' (unit_intermediate _ z hz)).trans
      simpa only [pow_one] using pow_le_pow_of_le_one zero_le (vp_lt_one (p := p)).le
        (by omega : 1≤r+1)
    · exact ih (z^p) (pow_integral p hz)

theorem normalized_critical_near (m r : ℕ) (hr : 1≤r)
    (z : E) (hz : v z≤1) :
    v (normalizedTargetValue p r (m*p^r) z - harmonicValue m (z^(p^r))) ≤ v P := by
  rw [normalizedTargetValue,SplitTowerScalar.target_eval,← harmonic_eq,mul_add,mul_one,add_sub_assoc]
  apply (Valuation.map_add v _ _).trans
  apply max_le
  · rw [map_pow]
    simpa only [pow_one] using pow_le_pow_of_le_one zero_le (vp_lt_one (p := p)).le hr
  · exact scaled_harmonic_near m r z hz

/-- For r≥2 the constant term is also invisible modulo p². -/
theorem normalized_critical_near_nonidentity (m r : ℕ) (hr : 2≤r)
    (z : E) (hz : v z≤1) (hzm : (z^(p^r))^m=1) (hzn : z^(p^r)≠1) :
    v (normalizedTargetValue p r (m*p^r) z - harmonicValue m (z^(p^r))) ≤ (v P)^2 := by
  rw [normalizedTargetValue,SplitTowerScalar.target_eval,← harmonic_eq,mul_add,mul_one,add_sub_assoc]
  apply (Valuation.map_add v _ _).trans
  apply max_le
  · rw [map_pow]
    exact pow_le_pow_of_le_one zero_le (vp_lt_one (p := p)).le hr
  · exact scaled_harmonic_near_nonidentity m r z hz hzm hzn

end Yamamura.Research.RamifiedShallowPrecision
