import Yamamura.Research.PadicClusterNorm
import Yamamura.Research.StructuralResidue25Orbit
import Yamamura.Research.StructuralResidueFibers
import Yamamura.Research.StructuralOddAt25
import Yamamura.Research.StructuralOddTransport

open Polynomial Yamamura Yamamura.Research.PadicModel Yamamura.Research.Residue25
open Yamamura.Research.ResidueFibers Yamamura.Research.PadicClusterNorm Yamamura.Research.StructuralOdd
open scoped Classical
namespace Yamamura.Research.Structural25

set_option maxRecDepth 5000
local instance : Fact (Nat.Prime 751) := ⟨by decide +kernel⟩

noncomputable def localMonic25 : ℚ_[751][X] :=
  (monicModel 751 25).map (algebraMap ℤ_[751] ℚ_[751])

theorem localMonic25_centerNorm :
    ‖localMonic25.eval 80‖ = (751 : ℝ)⁻¹ := by
  unfold localMonic25
  rw [monicModel_maps_truncatedLog 751 25 (by decide), eval_mul, eval_C, norm_mul]
  have hnorm : ‖((25 : ℕ) : ℚ_[751])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (by decide +kernel)
  have hval : ((↑((truncatedLog 25).eval 80)) : ℚ_[751]).valuation = 1 := by
    rw [Padic.valuation_ratCast, truncatedLog_25_at_80_valuation]
  have hne : ((↑((truncatedLog 25).eval 80)) : ℚ_[751]) ≠ 0 := by
    intro h
    rw [h, Padic.valuation_zero] at hval
    omega
  rw [hnorm, one_mul]
  change ‖((truncatedLog 25).map (algebraMap ℚ ℚ_[751])).eval
    ((algebraMap ℚ ℚ_[751]) 80)‖ = _
  rw [eval_map_apply]
  change ‖((↑((truncatedLog 25).eval 80)) : ℚ_[751])‖ = _
  rw [Padic.norm_eq_zpow_neg_valuation hne, hval, zpow_neg_one]; rfl

set_option maxHeartbeats 3500000 in
theorem localMonic25_swap {L : Type*} [Field L] [Algebra ℚ_[751] L]
    [FiniteDimensional ℚ_[751] L] [IsGalois ℚ_[751] L]
    (hs : (localMonic25.map (algebraMap ℚ_[751] L)).Splits) :
    let f := localMonic25.map (algebraMap ℚ_[751] L)
    ∃ τ : L ≃ₐ[ℚ_[751]] L, ∃ x y : L,
      x ∈ f.roots ∧ y ∈ f.roots ∧ x ≠ y ∧ τ x = y ∧ τ y = x ∧
      ∀ z ∈ f.roots, z ≠ x → z ≠ y → τ z = z := by
  let R := extensionIntegers 751 L
  let g := (monicModel 751 25).map (toExtensionIntegers 751 L)
  let f := localMonic25.map (algebraMap ℚ_[751] L)
  let i : R →+* L := R.subtype
  let red : R →+* IsLocalRing.ResidueField R := IsLocalRing.residue R
  let a : R := 80
  let P (x : L) : Prop := spectralNorm ℚ_[751] L ((80 : L) - x) < 1
  have hm : g.Monic := (monicModel_monic 751 25 (by decide) (by decide)).map _
  have hgs : g.Splits := model_splits_in_extensionIntegers 751 25 (by decide) (by decide) hs
  have hmap : g.map i = f := by
    change ((monicModel 751 25).map (toExtensionIntegers 751 L)).map i = _
    unfold f localMonic25
    rw [map_map, map_map]
    rfl
  have hroot : f.roots = g.roots.map i := by
    rw [← hmap, hgs.roots_map_of_injective R.subtype_injective]
  have hfilter : (g.roots.map i).filter P = (g.roots.filter fun x => red a = red x).map i := by
    rw [Multiset.filter_map]
    congr 1
    apply Multiset.filter_congr
    intro x _
    change spectralNorm ℚ_[751] L ((80 : L) - (x : L)) < 1 ↔ red a = red x
    have ha : (a : L) = 80 := map_ofNat i 80
    rw [← ha]
    exact (extension_residue_eq_iff_spectralNorm_sub_lt_one 751 a x).symm
  have hlist : res25 =
      1 :: (List.range' 1 25).map (fun j : ℕ => (j : ZMod 751)⁻¹) := by decide +kernel
  let k := IsLocalRing.ResidueField R
  let : Algebra (ZMod 751) k := extensionResidueAlgebra 751 L
  let j : ZMod 751 →+* k := algebraMap (ZMod 751) k
  have hred : g.map red = (C (25 : ZMod 751) * ofCoeffList res25).map j := by
    change ((monicModel 751 25).map (toExtensionIntegers 751 L)).map
      (IsLocalRing.residue R) = _
    rw [model_extension_reduction 751 25 (by decide), monicModel_toZMod 751 25 (by decide), ← hlist]
    rfl
  have haRed : red a = j 80 := by
    change red (80 : R) = j 80
    simp only [map_ofNat]
  have h25 : j (25 : ZMod 751) ≠ 0 :=
    (_root_.map_ne_zero j).mpr (by decide +kernel)
  have hcount : (f.roots.filter P).card = 2 := by
    rw [hroot, hfilter, Multiset.card_map,
      card_fiber_roots_eq_rootMultiplicity red g hm hgs (red a),
      hred, Polynomial.map_mul, map_C, rootMultiplicity_C_mul h25, haRed]
    exact (residue25_root_multiplicities (L := k)).1
  have hIntegral : ∀ x ∈ f.roots, spectralNorm ℚ_[751] L ((80 : L) - x) ≤ 1 := by
    intro x hx
    have hx0 := (isRoot_of_mem_roots hx).eq_zero
    change (localMonic25.map (algebraMap ℚ_[751] L)).eval x = 0 at hx0
    rw [eval_map_algebraMap] at hx0
    have hxnorm : spectralNorm ℚ_[751] L x ≤ 1 :=
      spectralNorm_root_le_one 751 25 (by decide) (by decide) x hx0
    have hnorma : spectralNorm ℚ_[751] L (80 : L) ≤ 1 := by
      rw [← map_ofNat (algebraMap ℚ_[751] L), spectralNorm_extends]
      exact (Padic.norm_natCast_eq_one_iff.mpr (by decide +kernel : (751 : ℕ).Coprime 80)).le
    let : NormedField L := spectralNorm.normedField ℚ_[751] L
    let : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := ℚ_[751]) (L := L))
    change ‖(80 : L) - x‖ ≤ 1
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max (80 : L) (-x)).trans
    rw [norm_neg, max_le_iff]
    exact ⟨hnorma, hxnorm⟩
  have heval : spectralNorm ℚ_[751] L (f.eval (80 : L)) = (751 : ℝ)⁻¹ := by
    rw [← map_ofNat (algebraMap ℚ_[751] L) 80]
    change spectralNorm ℚ_[751] L
      ((localMonic25.map (algebraMap ℚ_[751] L)).eval
        ((algebraMap ℚ_[751] L) 80)) = _
    rw [eval_map_apply, spectralNorm_extends, localMonic25_centerNorm]
  have hmon : f.Monic := ((monicModel_monic 751 25 (by decide) (by decide)).map _).map _
  have h := depth_one_double_cluster_has_nonbase_root 751 f hmon hs 80
  simp only [map_ofNat] at h
  obtain ⟨x, hx, hxP, hxBase⟩ := h hcount hIntegral heval
  have hmove := mt (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ_[751]) x).mpr hxBase
  push Not at hmove
  obtain ⟨σ, hσ⟩ := hmove
  let y := σ x
  have hxy : x ≠ y := hσ.symm
  have mapRoot (γ : L ≃ₐ[ℚ_[751]] L) (z : L) (hz : z ∈ f.roots) : γ z ∈ f.roots := by
    apply (mem_roots hmon.ne_zero).mpr
    change (localMonic25.map (algebraMap ℚ_[751] L)).eval (γ z) = 0
    have hz0 := (isRoot_of_mem_roots hz).eq_zero
    change (localMonic25.map (algebraMap ℚ_[751] L)).eval z = 0 at hz0
    rw [eval_map_algebraMap] at hz0 ⊢
    rw [aeval_algEquiv, AlgHom.comp_apply, hz0, map_zero]
  have mapP (γ : L ≃ₐ[ℚ_[751]] L) (z : L) : P (γ z) ↔ P z := by
    change spectralNorm ℚ_[751] L ((80 : L) - γ z) < 1 ↔
      spectralNorm ℚ_[751] L ((80 : L) - z) < 1
    have hh : (80 : L) - γ z = γ ((80 : L) - z) := by simp only [map_sub, map_ofNat]
    rw [hh, ← spectralNorm_eq_of_equiv γ ((80 : L) - z)]
  have hxP' : P x := hxP
  have hy : y ∈ f.roots := mapRoot σ x hx
  have hyP : P y := (mapP σ x).mpr hxP
  have hcover (z : L) (hz : z ∈ f.roots) (hzP : P z) : z = x ∨ z = y := by
    by_contra! hbad
    have hh : ({x,y,z} : Finset L) ⊆ (f.roots.filter P).toFinset := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [hx, hxP', hy, hyP, hz, hzP]
    have hle := (Finset.card_le_card hh).trans ((f.roots.filter P).toFinset_card_le)
    rw [hcount] at hle
    simp [hxy, hbad.1.symm, hbad.2.symm] at hle
  have hsy : σ y = x := by
    rcases hcover (σ y) (mapRoot σ y hy) ((mapP σ y).mpr hyP) with h | h
    · exact h
    · exact (hxy (σ.injective (show σ x = σ y from h.symm))).elim
  let ρ := σ^2
  have h2x : ρ x = x := by change (σ^2) x = x; rw [pow_two, AlgEquiv.mul_apply]; exact hsy
  have h2y : ρ y = y := by change (σ^2) y = y; rw [pow_two, AlgEquiv.mul_apply, hsy]
  have heven (k : ℕ) : (ρ^k) x = x ∧ (ρ^k) y = y := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', AlgEquiv.mul_apply, ih.1, ih.2, h2x, h2y, and_self]
  let τ := σ * ρ^42
  have htau : τ = σ^85 := by
    change σ * (σ^2)^42 = σ^85
    rw [← pow_mul, ← pow_succ']
  have htx : τ x = y := by
    change (σ * ρ^42) x = y
    rw [AlgEquiv.mul_apply, (heven 42).1]
  have hty : τ y = x := by
    change (σ * ρ^42) y = x
    rw [AlgEquiv.mul_apply, (heven 42).2]
    exact hsy
  refine ⟨τ,x,y,hx,hy,hxy,htx,hty,?_⟩
  intro z hz hzx hzy
  have hzP : ¬ P z := fun h => (hcover z hz h).elim hzx hzy
  obtain ⟨u,hu,huz⟩ := Multiset.mem_map.mp (hroot ▸ hz)
  have hno : red u ≠ j 80 := by
    intro h
    apply hzP
    rw [← huz]
    have hh := (extension_residue_eq_iff_spectralNorm_sub_lt_one 751 a u).mp (haRed.trans h.symm)
    change spectralNorm ℚ_[751] L ((80 : L) - (u : L)) < 1
    have ha : (a : L) = 80 := map_ofNat i 80
    rwa [ha] at hh
  let comp : (ZMod 751)[X] := (X - C 261) * (ofCoeffList gs * ofCoeffList Yamamura.Research.Residue25.hs)
  have hgeom : g.map red = (((X - C 80)^2) * comp).map j := by
    rw [hred, residue25_factor_geometry, ← mul_assoc, ← C_mul]
    have he : (25 : ZMod 751) * (-30) = 1 := by decide +kernel
    rw [he, C_1, one_mul]
  have hr0 : (g.map red).eval (red u) = 0 := by
    rw [eval_map_apply, (isRoot_of_mem_roots hu).eq_zero, map_zero]
  rw [hgeom, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
    eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_map_algebraMap] at hr0
  have hcomp : aeval (red u) comp = 0 :=
    (mul_eq_zero.mp hr0).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hno))
  let : Finite k := extensionResidue_finite 751 L
  let ψ := extensionResiduePrimeAction 751 L
  have hh := all_complement_fixed_pow85 (ψ σ) (red u) hcomp
  rw [← map_pow, ← htau] at hh
  have hredEq : red (extensionIntegerAut 751 τ u) = red u :=
    (extensionResiduePrimeAction_on_reduction 751 τ u).symm.trans hh
  obtain ⟨v,hv,hvz⟩ := Multiset.mem_map.mp (hroot ▸ mapRoot τ z hz)
  have hvu : v = extensionIntegerAut 751 τ u := by
    apply Subtype.ext
    change i v = τ (i u)
    rw [hvz, huz]
  have hsingle : (g.roots.filter (fun w => red u = red w)).card ≤ 1 := by
    rw [card_fiber_roots_eq_rootMultiplicity red g hm hgs,
      hred, Polynomial.map_mul, map_C, rootMultiplicity_C_mul h25]
    exact (residue25_root_multiplicities (L := k)).2 _ hno
  have heq : u = v := by
    apply Finset.card_le_one.mp ((g.roots.filter (fun w => red u = red w)).toFinset_card_le.trans hsingle)
    · simp [hu]
    · apply Multiset.mem_toFinset.mpr
      exact Multiset.mem_filter.mpr ⟨hv, hredEq.symm.trans (congrArg red hvu.symm)⟩
  rw [← hvz, ← huz, heq]


theorem truncatedLog_25_has_global_swap :
    ∃ τ : (truncatedLog 25).Gal, (globalAction (truncatedLog 25) τ).IsSwap := by
  let K := ℚ_[751]
  let E := localMonic25.SplittingField
  let : IsGalois K E :=
    { to_isSeparable := inferInstance
      to_normal := Normal.of_isSplittingField localMonic25 }
  let fp : K[X] := (truncatedLog 25).map (algebraMap ℚ K)
  let ff := localMonic25.map (algebraMap K E)
  have hs : ff.Splits := SplittingField.splits localMonic25
  obtain ⟨τ,x,y,hx,hy,hxy,hxτ,hyτ,hfix⟩ := localMonic25_swap (L := E) hs
  have hfmodel : localMonic25 = C ((25 : ℕ) : K) * fp :=
    monicModel_maps_truncatedLog 751 25 (by decide)
  have hff : ff = C ((25 : ℕ) : E) * fp.map (algebraMap K E) := by
    calc
      ff = (C ((25 : ℕ) : K) * fp).map (algebraMap K E) :=
        congrArg (fun g : K[X] => g.map (algebraMap K E)) hfmodel
      _ = _ := by rw [Polynomial.map_mul, map_C, map_natCast]
  have hm : ff.Monic := ((monicModel_monic 751 25 (by decide) (by decide)).map _).map _
  have hpl : (fp.map (algebraMap K E)).Splits :=
    hs.of_dvd hm.ne_zero (hff.symm ▸ dvd_mul_left _ _)
  have hq : ((truncatedLog 25).map (algebraMap ℚ E)).Splits := by
    rw [IsScalarTower.algebraMap_eq ℚ K E, ← Polynomial.map_map]
    exact hpl
  let : Fact ((fp.map (algebraMap K E)).Splits) := ⟨hpl⟩
  let : Fact (((truncatedLog 25).map (algebraMap ℚ E)).Splits) := ⟨hq⟩
  have hr : ff.roots = (fp.map (algebraMap K E)).roots := by
    rw [hff, roots_C_mul _ (by exact_mod_cast (by decide : (25 : ℕ) ≠ 0))]
  have hmem (z : E) : z ∈ fp.rootSet E ↔ z ∈ ff.roots := by
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def, hr]
  let a : fp.rootSet E := ⟨x,(hmem x).mpr hx⟩
  let b : fp.rootSet E := ⟨y,(hmem y).mpr hy⟩
  have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
  apply exists_swap_of_tower_swap (truncatedLog 25) τ
  refine ⟨a,b,hab,?_⟩
  ext z
  rw [Gal.galActionHom_restrict]
  by_cases ha : z = a
  · subst z
    rw [Equiv.swap_apply_left]
    exact hxτ
  · by_cases hb : z = b
    · subst z
      rw [Equiv.swap_apply_right]
      exact hyτ
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      exact hfix z ((hmem z).mp z.2)
        (fun h => ha (Subtype.ext h)) (fun h => hb (Subtype.ext h))

end Yamamura.Research.Structural25
