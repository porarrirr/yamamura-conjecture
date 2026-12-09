module

public import Yamamura.Research.PadicIntegralModel
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

public noncomputable section

open Polynomial
open scoped NNReal
namespace Yamamura.Research.PadicModel

/-- A root of the monic integral model has norm at most one in
every algebraic extension of the p-adic field. -/
theorem spectralNorm_root_le_one (p n : ℕ) [Fact (Nat.Prime p)]
    (hn : 0 < n) (hnp : n < p) {L : Type*} [Field L] [Algebra ℚ_[p] L]
    [Algebra.IsAlgebraic ℚ_[p] L] (x : L)
    (hx : aeval x ((monicModel p n).map (algebraMap ℤ_[p] ℚ_[p])) = 0) :
    spectralNorm ℚ_[p] L x ≤ 1 := by
  let f := (monicModel p n).map (algebraMap ℤ_[p] ℚ_[p])
  have hm : f.Monic := (monicModel_monic p n hn hnp).map _
  have hl : spectralNorm ℚ_[p] L x ≤ spectralValue f :=
    norm_root_le_spectralValue (f := spectralAlgNorm ℚ_[p] L)
      spectralAlgNorm_isPowMul isNonarchimedean_spectralNorm hm hx
  apply hl.trans ((spectralValue_le_one_iff hm).2 ?_)
  intro i
  change ‖((monicModel p n).map (algebraMap ℤ_[p] ℚ_[p])).coeff i‖ ≤ 1
  rw [coeff_map]
  exact PadicInt.norm_le_one _

private def extensionValuation (p : ℕ) [Fact (Nat.Prime p)] (L : Type*) [Field L]
    [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] : Valuation L ℝ≥0 :=
  letI : NormedField L := spectralNorm.normedField ℚ_[p] L
  letI : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := L))
  NormedField.valuation

/-- The unit ball of the spectral norm in an algebraic p-adic extension. -/
def extensionIntegers (p : ℕ) [Fact (Nat.Prime p)] (L : Type*) [Field L]
    [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] : ValuationSubring L :=
  (extensionValuation p L).valuationSubring

theorem mem_extensionIntegers_iff (p : ℕ) [Fact (Nat.Prime p)] {L : Type*} [Field L]
    [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] (x : L) :
    x ∈ extensionIntegers p L ↔ spectralNorm ℚ_[p] L x ≤ 1 := Iff.rfl

/-- The base-ring inclusion into the valuation ring of the extension. -/
def toExtensionIntegers (p : ℕ) [Fact (Nat.Prime p)] (L : Type*) [Field L]
    [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] :
    ℤ_[p] →+* extensionIntegers p L :=
  ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict
    (extensionIntegers p L) fun x => by
      rw [mem_extensionIntegers_iff, RingHom.comp_apply, spectralNorm_extends]
      exact PadicInt.norm_le_one x

/-- If the p-adic model splits in the extension field, the same model
already splits over its valuation ring. -/
theorem model_splits_in_extensionIntegers (p n : ℕ) [Fact (Nat.Prime p)]
    (hn : 0 < n) (hnp : n < p) {L : Type*} [Field L] [Algebra ℚ_[p] L]
    [Algebra.IsAlgebraic ℚ_[p] L]
    (hs : (((monicModel p n).map (algebraMap ℤ_[p] ℚ_[p])).map
      (algebraMap ℚ_[p] L)).Splits) :
    ((monicModel p n).map (toExtensionIntegers p L)).Splits := by
  let R := extensionIntegers p L
  let g := (monicModel p n).map (toExtensionIntegers p L)
  have hmap : g.map R.subtype =
      ((monicModel p n).map (algebraMap ℤ_[p] ℚ_[p])).map (algebraMap ℚ_[p] L) := by
    rw [show g = (monicModel p n).map (toExtensionIntegers p L) from rfl, map_map, map_map]
    rfl
  apply Splits.of_splits_map_of_injective R.subtype_injective (hmap.symm ▸ hs)
  intro x hx
  have hr := (isRoot_of_mem_roots hx).eq_zero
  rw [hmap, eval_map_algebraMap] at hr
  exact ⟨⟨x, (mem_extensionIntegers_iff p x).mpr
    (spectralNorm_root_le_one p n hn hnp x hr)⟩, rfl⟩

/-- The residue field of the spectral valuation has characteristic p. -/
theorem extensionResidue_charP (p : ℕ) [Fact (Nat.Prime p)]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] :
    CharP (IsLocalRing.ResidueField (extensionIntegers p L)) p := by
  let R := extensionIntegers p L
  apply (CharP.charP_iff_prime_eq_zero (Fact.out (p := Nat.Prime p))).mpr
  rw [← map_natCast (IsLocalRing.residue R), IsLocalRing.residue_eq_zero_iff]
  change (p : (extensionValuation p L).valuationSubring) ∈
    IsLocalRing.maximalIdeal (extensionValuation p L).valuationSubring
  rw [Valuation.mem_maximalIdeal_iff]
  change spectralNorm ℚ_[p] L (p : L) < 1
  rw [← map_natCast (algebraMap ℚ_[p] L), spectralNorm_extends]
  exact Padic.norm_p_lt_one

/-- Canonical prime-field map into the extension residue field. -/
def residuePrimeMap (p : ℕ) [Fact (Nat.Prime p)]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] :
    ZMod p →+* IsLocalRing.ResidueField (extensionIntegers p L) :=
  letI : CharP (IsLocalRing.ResidueField (extensionIntegers p L)) p := extensionResidue_charP p L
  ZMod.castHom (dvd_refl p) _

/-- Reduction in the valuation ring of the extension is the base change of
the explicit prime-field reduction, not merely a polynomial of the same degree. -/
theorem model_extension_reduction (p n : ℕ) [Fact (Nat.Prime p)] (hn : n < p)
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] :
    (((monicModel p n).map (toExtensionIntegers p L)).map
      (IsLocalRing.residue (extensionIntegers p L))) =
      ((monicModel p n).map PadicInt.toZMod).map (residuePrimeMap p L) := by
  rw [map_map, monicModel_map_field p n hn, monicModel_toZMod p n hn]
  simp only [Polynomial.map_mul, Polynomial.map_natCast, map_natCast, map_ofCoeffList,
    List.map_cons, List.map_map, map_one, Function.comp_def, map_inv₀]

/-- Automorphisms preserve the unit ball of the spectral norm. -/
def extensionIntegerAut (p : ℕ) [Fact (Nat.Prime p)] {L : Type*} [Field L]
    [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] (σ : L ≃ₐ[ℚ_[p]] L) :
    RingAut (extensionIntegers p L) where
  toFun x := ⟨σ (x : L), by
    rw [mem_extensionIntegers_iff, ← spectralNorm_eq_of_equiv σ (x : L)]
    exact (mem_extensionIntegers_iff p (x : L)).mp x.2⟩
  invFun x := ⟨σ.symm (x : L), by
    rw [mem_extensionIntegers_iff, ← spectralNorm_eq_of_equiv σ.symm (x : L)]
    exact (mem_extensionIntegers_iff p (x : L)).mp x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul σ (x : L) (y : L))
  map_add' x y := Subtype.ext (map_add σ (x : L) (y : L))

/-- The automorphism action on the valuation ring is compatible with powers. -/
def extensionIntegerAction (p : ℕ) [Fact (Nat.Prime p)] (L : Type*) [Field L]
    [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] :
    (L ≃ₐ[ℚ_[p]] L) →* RingAut (extensionIntegers p L) where
  toFun := extensionIntegerAut p
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

/-- Reduction is equivariant for the induced action on the residue field. -/
def extensionResidueAction (p : ℕ) [Fact (Nat.Prime p)] (L : Type*) [Field L]
    [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] :
    (L ≃ₐ[ℚ_[p]] L) →* RingAut (IsLocalRing.ResidueField (extensionIntegers p L)) :=
  IsLocalRing.ResidueField.mapAut.comp (extensionIntegerAction p L)

theorem extensionResidueAction_on_reduction (p : ℕ) [Fact (Nat.Prime p)] {L : Type*}
    [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] (σ : L ≃ₐ[ℚ_[p]] L)
    (x : extensionIntegers p L) :
    extensionResidueAction p L σ (IsLocalRing.residue _ x) =
      IsLocalRing.residue _ (extensionIntegerAut p σ x) := by
  simp [extensionResidueAction, extensionIntegerAction,
    IsLocalRing.ResidueField.mapAut_apply, IsLocalRing.ResidueField.mapEquiv_apply]

/-- The compact unit ball of a finite p-adic extension has finite
residue field: a finite net of radius one contains a representative of
every residue class. -/
theorem extensionResidue_finite (p : ℕ) [Fact (Nat.Prime p)]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] :
    Finite (IsLocalRing.ResidueField (extensionIntegers p L)) := by
  let : NormedField L := spectralNorm.normedField ℚ_[p] L
  let : NormedAlgebra ℚ_[p] L := spectralNorm.normedAlgebra ℚ_[p] L
  let : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let R := extensionIntegers p L
  have hc : IsCompact (R : Set L) := by
    convert isCompact_closedBall (0 : L) 1 using 1
    ext x
    rw [SetLike.mem_coe, mem_extensionIntegers_iff, Metric.mem_closedBall, dist_zero_right]
    rfl
  let : CompactSpace R := isCompact_iff_compactSpace.mp hc
  have ht : TotallyBounded (Set.univ : Set R) := isCompact_univ.totallyBounded
  obtain ⟨t, _, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded ht 1 zero_lt_one
  rw [← Set.finite_univ_iff]
  refine (htf.image (IsLocalRing.residue R)).subset ?_
  intro z _
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  have hh := hcov (Set.mem_univ x)
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hh
  obtain ⟨y, hyt, hdist⟩ := hh
  refine ⟨y, hyt, ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  refine (Valuation.mem_maximalIdeal_iff L (extensionValuation p L)
      (a := (x - y : R))).mpr ?_
  change ‖(x : L) - (y : L)‖ < 1
  change dist (x : L) (y : L) < 1 at hdist
  simpa only [dist_eq_norm] using hdist

/-- Algebra over the canonical prime field of the extension residue field. -/
@[instance_reducible] def extensionResidueAlgebra (p : ℕ) [Fact (Nat.Prime p)]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] :
    Algebra (ZMod p) (IsLocalRing.ResidueField (extensionIntegers p L)) :=
  (residuePrimeMap p L).toAlgebra

/-- The induced automorphisms fix the prime field, and the action
is compatible with powers in the original Galois group. -/
def extensionResiduePrimeAction (p : ℕ) [Fact (Nat.Prime p)]
    (L : Type*) [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L] :
    let k := IsLocalRing.ResidueField (extensionIntegers p L)
    letI := extensionResidueAlgebra p L
    (L ≃ₐ[ℚ_[p]] L) →* (k ≃ₐ[ZMod p] k) := by
  let k := IsLocalRing.ResidueField (extensionIntegers p L)
  letI := extensionResidueAlgebra p L
  let f := extensionResidueAction p L
  let g (σ : L ≃ₐ[ℚ_[p]] L) : k ≃ₐ[ZMod p] k :=
    { f σ with
      commutes' := fun x => by
        rw [← ZMod.natCast_zmod_val x, map_natCast]
        exact map_natCast (f σ) x.val }
  exact
    { toFun := g
      map_one' := AlgEquiv.toRingEquiv_injective (f.map_one)
      map_mul' := fun σ τ => AlgEquiv.toRingEquiv_injective (f.map_mul σ τ) }

theorem extensionResiduePrimeAction_on_reduction (p : ℕ) [Fact (Nat.Prime p)]
    {L : Type*} [Field L] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L]
    (σ : L ≃ₐ[ℚ_[p]] L) (x : extensionIntegers p L) :
    extensionResiduePrimeAction p L σ (IsLocalRing.residue _ x) =
      IsLocalRing.residue _ (extensionIntegerAut p σ x) := by
  exact extensionResidueAction_on_reduction p σ x

theorem extension_residue_eq_iff_spectralNorm_sub_lt_one
    (p : ℕ) [Fact (Nat.Prime p)] {L : Type*} [Field L]
    [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L]
    (x y : extensionIntegers p L) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔
      spectralNorm ℚ_[p] L ((x : L) - (y : L)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact Valuation.mem_maximalIdeal_iff L (extensionValuation p L) (a := x - y)

end Yamamura.Research.PadicModel
