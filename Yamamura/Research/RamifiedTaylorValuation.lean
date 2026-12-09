module

public import Yamamura.Research.RamifiedCubicCutoff
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

public section

open Polynomial Finset

namespace Yamamura.Research.RamifiedTaylorValuation

variable {E Γ : Type*} [CommRing E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ)

/-- A strictly dominant monomial determines the valuation of the polynomial.
Under integral coefficient bounds, the first unit coefficient suffices when
the lower coefficients are small relative to its monomial. -/
theorem valuation_eval_of_cutoff (Q : E[X]) {x : E} {k : ℕ}
    (hx0 : 0 < v x) (hx1 : v x < 1)
    (hint : ∀ i, v (Q.coeff i) ≤ 1)
    (hk : v (Q.coeff k) = 1)
    (hlow : ∀ i < k, v (Q.coeff i) < (v x)^k) :
    v (Q.eval x) = (v x)^k := by
  have hkn : k < Q.natDegree+1 := by
    apply Nat.lt_succ_of_le
    apply le_natDegree_of_ne_zero
    intro hz
    simp [hz] at hk
  rw [Q.eval_eq_sum_range' (Nat.lt_succ_self _) x]
  calc
    _ = v (Q.coeff k * x^k) := by
      apply v.map_sum_eq_of_lt (mem_range.mpr hkn)
      intro i hi
      have hik : i ≠ k := by simpa only [mem_sdiff, mem_singleton] using (mem_sdiff.mp hi).2
      rw [map_mul, map_mul, map_pow, map_pow, hk, one_mul]
      rcases lt_or_gt_of_ne hik with hil | hir
      · exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le hx1.le))
          (hlow i hil)
      · exact (mul_le_of_le_one_left' (hint i)).trans_lt
          (pow_lt_pow_right_of_lt_one₀ hx0 hx1 hir)
    _ = _ := by rw [map_mul, map_pow, hk, one_mul]

/-- Terms one full uniformizer level deeper cannot change a leading
strictly fractional valuation. -/
theorem valuation_add_deeper {a b x π : E} {k m e : ℕ}
    (hx0 : 0 < v x) (hx1 : v x < 1) (hkm : k < m)
    (hπ : v π = (v x)^m)
    (ha : v a = (v π)^e*(v x)^k) (hb : v b ≤ (v π)^(e+1)) :
    v (a+b) = (v π)^e*(v x)^k := by
  rw [← ha]
  apply v.map_add_eq_of_lt_left
  apply hb.trans_lt
  rw [ha,pow_succ]
  apply mul_lt_mul_of_pos_left
  · rw [hπ]
    exact pow_lt_pow_right_of_lt_one₀ hx0 hx1 hkm
  · rw [hπ]
    exact pow_pos (pow_pos hx0 _) _

/-- An integral-valued scalar cannot cancel a term with strictly fractional
valuation. The scalar may be zero, and the scale need not be a uniformizer
of the larger (ramified) valued field. -/
theorem valuation_add_integral_fractional {a b x π : E} {k m : ℕ}
    (hx0 : 0 < v x) (hx1 : v x < 1) (hk0 : 0 < k) (hkm : k < m)
    (hπ : v π = (v x)^m)
    (ha : v a = 0 ∨ ∃ z : ℤ, v a = (v π)^z)
    (hb : v b = (v x)^k) :
    v (a+b) = max (v a) (v b) := by
  apply v.map_add_of_distinct_val
  rcases ha with ha | ⟨z,ha⟩
  · rw [ha,hb]
    exact (pow_pos hx0 k).ne
  · intro he
    rw [ha,hb,hπ, ← zpow_natCast (v x) m, ← zpow_mul, ← zpow_natCast (v x) k] at he
    have hz := zpow_right_injective₀ hx0 hx1.ne he
    have hm : (0 : ℤ) ≤ (m : ℤ) := by omega
    by_cases hz0 : z ≤ 0
    · have hh := mul_nonpos_of_nonneg_of_nonpos hm hz0
      omega
    · have h1 : (1 : ℤ) ≤ z := by omega
      have hh := mul_le_mul_of_nonneg_left h1 hm
      rw [mul_one] at hh
      omega

/-- Integral/fractional noncancellation with an arbitrary integral
scaling power on the fractional summand. -/
theorem valuation_add_integral_scaled_fractional {a b x π : E} {k m e : ℕ}
    (hx0 : 0 < v x) (hx1 : v x < 1) (hk0 : 0 < k) (hkm : k < m)
    (hπ : v π = (v x)^m)
    (ha : v a = 0 ∨ ∃ z : ℤ, v a = (v π)^z)
    (hb : v b = (v π)^e*(v x)^k) :
    v (a+b) = max (v a) (v b) := by
  apply v.map_add_of_distinct_val
  rcases ha with ha | ⟨z,ha⟩
  · rw [ha,hb,hπ]
    exact (mul_pos (pow_pos (pow_pos hx0 _) _) (pow_pos hx0 _)).ne
  · have heq₁ : v a = (v x)^((m : ℤ)*z) := by
      rw [ha,hπ,zpow_mul,zpow_natCast]
    have heq₂ : v b = (v x)^((m : ℤ)*(e : ℤ)+(k : ℤ)) := by
      rw [hb,hπ,zpow_add₀ hx0.ne',zpow_mul,zpow_natCast,zpow_natCast,zpow_natCast]
    intro he
    rw [heq₁,heq₂] at he
    have hz := zpow_right_injective₀ hx0 hx1.ne he
    have hm : (0 : ℤ) ≤ (m : ℤ) := by omega
    by_cases he' : z ≤ (e : ℤ)
    · have hh := mul_le_mul_of_nonneg_left he' hm
      omega
    · have hle : (e : ℤ)+1 ≤ z := by omega
      have hh := mul_le_mul_of_nonneg_left hle hm
      rw [mul_add,mul_one] at hh
      omega

variable {A K : Type*} [CommRing A] [Field K]

/-- This packages the lift step for coefficients in an unramified valuation
ring mapping into a larger valued ring. The hypotheses on the maps record
exactly the unit and uniformizer bounds used by this step. -/
theorem valuation_eval_of_residue_cutoff (inc : A →+* E) (res : A →+* K)
    (Q : A[X]) {x π : E} {k m : ℕ}
    (hx0 : 0 < v x) (hx1 : v x < 1)
    (hπ : v π = (v x)^m) (hkm : k < m)
    (hint : ∀ a, v (inc a) ≤ 1)
    (hdiv : ∀ a, res a = 0 → v (inc a) ≤ v π)
    (hunit : ∀ a, res a ≠ 0 → v (inc a) = 1)
    (hk : (Q.map res).coeff k ≠ 0)
    (hlow : ∀ i < k, (Q.map res).coeff i = 0) :
    v ((Q.map inc).eval x) = (v x)^k := by
  refine valuation_eval_of_cutoff v (Q.map inc) hx0 hx1 ?_ ?_ ?_
  · intro i
    rw [coeff_map]
    exact hint _
  · rw [coeff_map]
    exact hunit _ (by simpa only [coeff_map] using hk)
  · intro i hi
    rw [coeff_map]
    have hz : res (Q.coeff i) = 0 := by simpa only [coeff_map] using hlow i hi
    exact ((hdiv _ hz).trans_eq hπ).trans_lt (pow_lt_pow_right_of_lt_one₀ hx0 hx1 hkm)

/-- The abstract residue assumptions follow in a local coefficient ring
whose maximal ideal is generated by π, once its image is integral. -/
theorem local_residue_bounds [IsLocalRing A] (inc : A →+* E) (π : A)
    (hmax : IsLocalRing.maximalIdeal A = Ideal.span {π})
    (hint : ∀ a, v (inc a) ≤ 1) :
    (∀ a, IsLocalRing.residue A a = 0 → v (inc a) ≤ v (inc π)) ∧
    (∀ a, IsLocalRing.residue A a ≠ 0 → v (inc a) = 1) := by
  constructor
  · intro a ha
    have hm := (IsLocalRing.residue_eq_zero_iff a).mp ha
    rw [hmax, Ideal.mem_span_singleton] at hm
    obtain ⟨b,hb⟩ := hm
    rw [hb,map_mul,map_mul]
    exact mul_le_of_le_one_right' (hint b)
  · intro a ha
    obtain ⟨u,rfl⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit a).mp ha
    refine le_antisymm (hint _) ?_
    have h := mul_le_of_le_one_right' (a := v (inc (u : A))) (hint (↑u⁻¹ : A))
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one] at h
    exact h

/-- The primitive root parameter has the correct fractional size. For each
geometric quotient, its residue is the corresponding nonzero integer. -/
theorem primitive_parameter_pow [IsDomain A] {p : ℕ} [CharP K p]
    (hp : p.Prime) (inc : A →+* E) (res : A →+* K) {t : A}
    (ht : IsPrimitiveRoot t p) (ht1 : res t = 1)
    (hunit : ∀ a, res a ≠ 0 → v (inc a) = 1) :
    (v (inc t-1))^(p-1) = v (p : E) := by
  have he : p-1+1 = p := Nat.sub_add_cancel hp.one_le
  have ht' : IsPrimitiveRoot t (p-1+1) := he.symm ▸ ht
  have hprod := ht'.prod_one_sub_pow_eq_order
  have hr : (∏ i ∈ range (p-1), (1 - t^(i+1))) = (p : A) := by
    have hh : ((p-1 : ℕ) : A)+1 = (p : A) := by
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun j : ℕ => (j : A)) he
    exact hprod.trans hh
  have hv := congrArg (fun a : A => v (inc a)) hr
  simp only [map_prod, map_natCast] at hv
  calc
    (v (inc t-1))^(p-1) = ∏ i ∈ range (p-1), v (inc t-1) := by simp
    _ = ∏ i ∈ range (p-1), v (inc (1-t^(i+1))) := ?_
    _ = v (p : E) := hv
  refine prod_congr rfl fun i hi => ?_
  have hni : (i+1 : ℕ) < p := by have := mem_range.mp hi; omega
  have hnz : (((i+1 : ℕ) : K)) ≠ 0 := by
    intro hz
    have h := Nat.le_of_dvd (Nat.succ_pos i) ((CharP.cast_eq_zero_iff K p _).mp hz)
    omega
  have hg : v (inc (∑ j ∈ range (i+1), t^j)) = 1 := by
    apply hunit
    simpa [ht1] using hnz
  have hgs := geom_sum_mul t (i+1)
  have hvg := congrArg (fun a : A => v (inc a)) hgs
  simp only [map_mul, hg, one_mul, map_sub, map_one] at hvg
  calc
    _ = v (inc (t^(i+1)-1)) := by simpa only [map_sub,map_one] using hvg
    _ = _ := by rw [← neg_sub (1 : A) (t^(i+1)), map_neg, v.map_neg]

/-- Apply the checked cubic cutoff to a lifted finite-logarithm layer.
The conclusion describes the valuation before the external power of p is
restored. The nonidentity residue input need not be Frobenius-fixed. -/
theorem valuation_eval_of_lifted_reciprocalTwo {p : ℕ} [CharP K p]
    (hp : p.Prime) (h3 : 3 ≤ p)
    (inc : A →+* E) (res : A →+* K) (Q : A[X]) {x π : E} {w : K}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hx0 : 0 < v x) (hx1 : v x < 1)
    (hπ : v π = (v x)^(p-1))
    (hint : ∀ a, v (inc a) ≤ 1)
    (hdiv : ∀ a, res a = 0 → v (inc a) ≤ v π)
    (hunit : ∀ a, res a ≠ 0 → v (inc a) = 1)
    (hQ : Q.map res =
      taylor 1 (RamifiedCubicCutoff.reciprocalTwo p w) -
        C ((RamifiedCubicCutoff.reciprocalTwo p w).eval 1)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ v ((Q.map inc).eval x) = (v x)^k := by
  obtain ⟨k,hk1,hk3,hkp,hkn,hklo⟩ := RamifiedCubicCutoff.taylor_cutoff_oddPrime hp h3 hw0 hw1
  refine ⟨k,hk1,hk3,valuation_eval_of_residue_cutoff v inc res Q hx0 hx1
    hπ hkp hint hdiv hunit ?_ ?_⟩
  · rw [hQ, coeff_sub, coeff_C, ite_eq_right (by omega : k ≠ 0), sub_zero]
    exact hkn
  · intro i hi
    by_cases h0 : i = 0
    · subst i
      rw [hQ, coeff_sub, taylor_coeff_zero, coeff_C_zero, sub_self]
    · rw [hQ, coeff_sub, coeff_C, ite_eq_right h0, sub_zero]
      exact hklo i (by omega) hi

end Yamamura.Research.RamifiedTaylorValuation
