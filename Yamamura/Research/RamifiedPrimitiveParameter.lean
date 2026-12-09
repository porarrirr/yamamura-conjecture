module

public import Yamamura.Research.RamifiedTaylorValuation
public import Mathlib.RingTheory.Valuation.ValuationSubring

public noncomputable section

namespace Yamamura.Research.RamifiedPrimitiveParameter

open RamifiedTaylorValuation

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]

/-- Discharge the residue and valuation inputs for the primitive p-th-root
parameter in any valued field whose prime p has positive valuation less
than 1 in multiplicative notation. -/
theorem valuation_primitive_parameter (v : Valuation E Γ) {p : ℕ} (hp : p.Prime)
    {μ : E} (hμ : IsPrimitiveRoot μ p)
    (hp0 : 0 < v (p : E)) (hp1 : v (p : E) < 1) :
    0 < v (μ-1) ∧ v (μ-1) < 1 ∧ v (p : E) = (v (μ-1))^(p-1) := by
  let S := v.valuationSubring
  let R := IsLocalRing.ResidueField S
  let inc : S →+* E := S.toSubring.subtype
  let res : S →+* R := IsLocalRing.residue S
  have hpS : (p : S) ∈ IsLocalRing.maximalIdeal S := by
    apply (v.mem_maximalIdeal_iff).2
    exact hp1
  have hpR : (p : R) = 0 := by
    rw [← map_natCast res]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hpS
  have hcd : ringChar R ∣ p :=
    (CharP.cast_eq_zero_iff R (ringChar R) p).mp hpR
  have hc : ringChar R = p :=
    (hp.eq_one_or_self_of_dvd _ hcd).resolve_left (CharP.char_ne_one R _)
  let _ : CharP R p := (ringChar.eq_iff (R := R)).mp hc
  let _ : ExpChar R p := ExpChar.prime hp
  have hvμ : v μ = 1 := by
    have h := congrArg v hμ.pow_eq_one
    rw [map_pow,map_one] at h
    exact (pow_eq_one_iff_of_nonneg zero_le hp.ne_zero).mp h
  let μS : S := ⟨μ, hvμ.le⟩
  have hμS : IsPrimitiveRoot μS p :=
    (IsPrimitiveRoot.map_iff_of_injective (f := inc) Subtype.val_injective).mp hμ
  have hμR : res μS = 1 := by
    apply frobenius_inj R p
    change (res μS)^p = (1:R)^p
    rw [← map_pow,hμS.pow_eq_one,map_one,one_pow]
  have hunit : ∀ a : S, res a ≠ 0 → v (inc a) = 1 := by
    intro a ha
    have hnm : a ∉ IsLocalRing.maximalIdeal S :=
      mt (IsLocalRing.residue_eq_zero_iff a).2 ha
    exact le_antisymm a.2 (le_of_not_gt (mt (v.mem_maximalIdeal_iff (a := a)).2 hnm))
  have hv := primitive_parameter_pow v hp inc res hμS hμR hunit
  have hv' : v (p : E) = (v (μ-1))^(p-1) := hv.symm
  have hne : p-1 ≠ 0 := by have := hp.two_le; omega
  have h0 : 0 < v (μ-1) := by
    by_contra! h
    rw [le_antisymm h zero_le,zero_pow hne] at hv'
    exact hp0.ne' hv'
  have h1 : v (μ-1) < 1 := by
    by_contra! h
    have hpow : 1 ≤ (v (μ-1))^(p-1) := one_le_pow₀ h
    rw [← hv'] at hpow
    exact (not_le_of_gt hp1) hpow
  exact ⟨h0,h1,hv'⟩

end Yamamura.Research.RamifiedPrimitiveParameter
