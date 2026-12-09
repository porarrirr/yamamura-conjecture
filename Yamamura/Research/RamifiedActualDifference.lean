module

public import Yamamura.Research.RamifiedActualLayerValues
import Mathlib.Tactic.Ring

public noncomputable section

open Finset Polynomial

namespace Yamamura.Research.RamifiedActualDifference

open RamifiedActualLayerPartition RamifiedActualLayerValues RamifiedTaylorValuation

variable {A E K Γ : Type*} [CommRing A] [Field E] [CharZero E] [Field K]
  [LinearOrderedCommGroupWithZero Γ]

/-- The normalized critical value of the fixed rational target. -/
@[expose] def normalizedTargetValue (p scale N : ℕ) (z : E) : E :=
  (p : E)^scale * ((Yamamura.truncatedLog N).map (Rat.castHom E)).eval z

/-- Exact fractional valuation for the actual target-polynomial difference,
conditional only on the specified unramified coefficient and ramified
root inputs. The first layer wins strictly over every term of the
explicitly assembled higher remainder. -/
theorem valuation_actual_critical_difference {p : ℕ} [CharP K p]
    (v : Valuation E Γ) (inc : A →+* E) (res : A →+* K) (hp : p.Prime) (h3 : 3 ≤ p)
    (n e d h : ℕ) (w : A) (t : E) (hwn : w^n = 1)
    (ht : t^(p^(h+1)) = 1)
    (hu1 : IsUnit (1-w^(p^(h+1)))) (hur : res (w^(p^(h+1))) ≠ 1)
    (hw0 : res (w^(p^h)) ≠ 0) (hw1 : res (w^(p^h)) ≠ 1) (hnp : (n : K) ≠ 0)
    (h0 : 0 < v (t^(p^h)-1)) (h1 : v (t^(p^h)-1) < 1)
    (hpv : v (p : E) = (v (t^(p^h)-1))^(p-1))
    (f : ℕ → A) (hf : ∀ j, ¬p ∣ j → (j : A)*f j = 1)
    (hint : ∀ a, v (inc a) ≤ 1)
    (hdiv : ∀ a, res a = 0 → v (inc a) ≤ v (p : E))
    (hunit : ∀ a, res a ≠ 0 → v (inc a) = 1) :
    let N := n*p^(d+(h+1))
    let base := normalizedTargetValue p (e+d+(h+1)) N (inc w)
    let value := normalizedTargetValue p (e+d+(h+1)) N (inc w*t)
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ k < p-1 ∧
      v (value-base) = (v (p : E))^(e+2*d+2)*(v (t^(p^h)-1))^k ∧
      k = RamifiedCubicCutoff.cutoffIndex p (res w) ∧
      ((v base = 0 ∨ ∃ z : ℤ, v base = (v (p : E))^z) →
        v value = max (v base) ((v (p : E))^(e+2*d+2)*(v (t^(p^h)-1))^k)) := by
  dsimp only
  let μ := t^(p^h)
  let φ : ℕ → E := fun a =>
    (p : E)^(e+d+(h+1)-a) *
      unitDiff p (n*p^(d+(h+1)-a)) ((inc w)^(p^a)) (t^(p^a))
  have hsum :
      (p : E)^(e+d+(h+1))*criticalDiff (n*p^(d+(h+1))) (inc w) t =
        (∑ a ∈ range h, φ a) + φ h := by
    rw [scaled_criticalDiff_layers p n e d (h+1) hp.pos (inc w) t ht, sum_range_succ]
  have ht1 : μ^p = 1 := by
    dsimp [μ]
    rw [← pow_mul, ← pow_succ]
    exact ht
  have huw : (w^(p^(h+1)))^(n*p^d) = 1 := by
    rw [← pow_mul, show p^(h+1)*(n*p^d) = n*(p^(h+1)*p^d) by ring, pow_mul,hwn,one_pow]
  have hwb : (w^(p^h))^p = w^(p^(h+1)) := by rw [← pow_mul, ← pow_succ]
  obtain ⟨k,hk1,hk3,hkp,hlead,hki⟩ := valuation_actual_first_unit_layer v inc res hp h3
    n d (w^(p^h)) ht1
    (by rw [pow_mul,hwb]; simpa only [pow_mul] using huw)
    (by rwa [hwb])
    (by rwa [hwb])
    hw0 hw1 hnp h0 h1 hpv f hf hint hdiv hunit
  have hlead' : v (φ h) = (v (p : E))^(e+2*d+2)*(v (μ-1))^k := by
    dsimp [φ]
    rw [show e+d+(h+1)-h = e+d+1 by omega, show d+(h+1)-h = d+1 by omega,
      map_mul,map_pow, ← map_pow inc,hlead,← mul_assoc, ← pow_add]
    congr 2
    omega
  have hvt : v t = 1 := by
    have h := congrArg v ht
    rw [map_pow,map_one] at h
    exact (pow_eq_one_iff_of_nonneg zero_le (by exact (pow_pos hp.pos _).ne')).mp h
  have hvp : v (p : E) ≤ 1 := by
    rw [hpv]
    exact pow_le_one₀ zero_le h1.le
  have hxunit : v (inc (1-w^(p^(h+1)))) = 1 := by
    apply hunit
    simpa only [map_sub,map_one] using sub_ne_zero.mpr hur.symm
  have htail : v (∑ a ∈ range h, φ a) ≤ (v (p : E))^(e+2*d+3) := by
    apply v.map_sum_le
    intro a ha
    have ha' := mem_range.mp ha
    let j := h+1-a
    have hj : 2 ≤ j := by dsimp [j]; omega
    have hjadd : a+j = h+1 := by dsimp [j]; omega
    have hchar : (w^(p^a))^(p^j) = w^(p^(h+1)) := by
      rw [← pow_mul, ← pow_add, hjadd]
    have htt : (t^(p^a))^(p^j) = 1 := by
      rw [← pow_mul, ← pow_add, hjadd]
      exact ht
    have hunitpart :=
      valuation_actual_unit_layer_le v inc (j := j) hp.pos (by omega) n d
        (w^(p^a)) htt (by rw [map_pow,hvt,one_pow]) (by rwa [hchar])
        (by rwa [hchar]) (by rwa [hchar]) f hf hint
    have hdeg : d+(h+1)-a = j+d := by dsimp [j]; omega
    have hExp : e+d+(h+1)-a+(j+d) = e+2*(j+d) := by dsimp [j]; omega
    unfold φ
    rw [map_mul,map_pow,hdeg, ← map_pow inc]
    calc
      _ ≤ (v (p : E))^(e+d+(h+1)-a)*(v (p : E))^(j+d) :=
        mul_le_mul_of_nonneg_left hunitpart zero_le
      _ = (v (p : E))^(e+2*(j+d)) := by rw [← pow_add,hExp]
      _ ≤ _ := pow_le_pow_of_le_one zero_le hvp (by omega)
  have hki' : k = RamifiedCubicCutoff.cutoffIndex p (res w) := by
    rw [map_pow, RamifiedCubicCutoff.cutoffIndex_frobenius_pow hp] at hki
    exact hki
  let base := normalizedTargetValue p (e+d+(h+1)) (n*p^(d+(h+1))) (inc w)
  let value := normalizedTargetValue p (e+d+(h+1)) (n*p^(d+(h+1))) (inc w*t)
  have hv : v (value-base) = (v (p : E))^(e+2*d+2)*(v (t^(p^h)-1))^k := by
    unfold value base normalizedTargetValue
    rw [← mul_sub,target_eval_difference,hsum,add_comm]
    exact valuation_add_deeper v h0 h1 hkp hpv hlead' htail
  refine ⟨k,hk1,hk3,hkp,hv,hki',?_⟩
  intro ha
  have he : value = base+(value-base) := by ring
  change v value = _
  rw [he]
  simpa only [hv] using valuation_add_integral_scaled_fractional v h0 h1 (by omega) hkp hpv ha hv

end Yamamura.Research.RamifiedActualDifference
