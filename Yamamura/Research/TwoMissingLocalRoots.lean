module

public import Yamamura.Research.OddSquareGalois
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
/-! # Detecting a transposition by a deficit of two local roots -/

public noncomputable section
open Polynomial Equiv
open scoped Polynomial
namespace Yamamura.Research.SmallLift
variable {p : ℕ} [Fact p.Prime]

private theorem residue_zero_iff (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact PadicInt.not_isUnit_iff

private theorem residue_eval (x : ℤ_[p]) (P : ℤ[X]) :
    PadicInt.toZMod (aeval x P) = aeval (PadicInt.toZMod x) P :=
  (aeval_algHom_apply PadicInt.toZMod.toIntAlgHom x P).symm

/-- A simple residue root has a unique integral lift. -/
theorem uniqueLift (P : ℤ[X]) (a : ZMod p) (ha : aeval a P = 0)
    (hd : aeval a P.derivative ≠ 0) :
    ∃! z : ℤ_[p], aeval z P = 0 ∧ PadicInt.toZMod z = a := by
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective PadicInt.toZMod a
  have hx0 : ‖aeval x P‖ < 1 := by
    rw [← residue_zero_iff, residue_eval, hx, ha]
  have hx1 : ‖aeval x P.derivative‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    rw [← residue_zero_iff, residue_eval, hx]
    exact hd
  obtain ⟨z, hz, hdist, _, huniq⟩ := hensels_lemma (F := P) (a := x)
    (by rw [hx1, one_pow]; exact hx0)
  rw [hx1, ← residue_zero_iff, map_sub, hx, sub_eq_zero] at hdist
  refine ⟨z, ⟨hz, hdist⟩, fun y hy => huniq y hy.1 ?_⟩
  rw [hx1, ← residue_zero_iff, map_sub, hx, hy.2, sub_self]

/-- For a monic integral scaling, these residue roots count all local roots. -/
theorem card_local_roots (f : ℚ[X]) (hf : f ≠ 0) (P : ℤ[X]) (hm : P.Monic)
    (scale : ℚ_[p]) (hs : scale ≠ 0)
    (heq : ∀ x : ℚ_[p], aeval (scale * x) P = 0 ↔ aeval x f = 0)
    (s : Finset (ZMod p))
    (hspec : ∀ a : ZMod p, a ∈ s ↔ aeval a P = 0)
    (hsim : ∀ a ∈ s, aeval a P.derivative ≠ 0) :
    Fintype.card (f.rootSet ℚ_[p]) = s.card := by
  have lifts (a : s) := uniqueLift (p := p) P a.val ((hspec a.val).mp a.property) (hsim a.val a.property)
  choose z hz huniq using lifts
  let i := algebraMap ℤ_[p] ℚ_[p]
  have hi : Function.Injective i := IsFractionRing.injective ℤ_[p] ℚ_[p]
  let g : s → f.rootSet ℚ_[p] := fun a =>
    ⟨i (z a) / scale, (mem_rootSet_of_ne hf).mpr (by
      rw [← heq, mul_div_cancel₀ _ hs, aeval_algebraMap_apply, (hz a).1, map_zero])⟩
  have hinj : Function.Injective g := by
    intro a b hab
    have he : i (z a) / scale = i (z b) / scale := congrArg Subtype.val hab
    have hh := hi ((div_left_inj₀ hs).mp he)
    exact Subtype.ext ((hz a).2.symm.trans ((congrArg PadicInt.toZMod hh).trans (hz b).2))
  have hsur : Function.Surjective g := by
    intro x
    have hx := (heq x).mpr ((mem_rootSet_of_ne hf).mp x.property)
    have hint : IsIntegral ℤ (scale * x.val) := ⟨P, hm, hx⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.tower_top (A := ℤ_[p]))
    have hy0 : aeval y P = 0 := by
      apply hi
      change algebraMap ℤ_[p] ℚ_[p] (aeval y P) = algebraMap ℤ_[p] ℚ_[p] 0
      rw [← aeval_algebraMap_apply, hy, hx, map_zero]
    let a : s := ⟨PadicInt.toZMod y, (hspec _).mpr (by rw [← residue_eval, hy0, map_zero])⟩
    have hzy : y = z a := huniq a y ⟨hy0, rfl⟩
    refine ⟨a, Subtype.ext ?_⟩
    change i (z a) / scale = x.val
    rw [← hzy, div_eq_iff hs, mul_comm]
    exact hy
  rw [← Fintype.card_of_bijective (f := g) ⟨hinj, hsur⟩, Fintype.card_coe]

/-- Exactly two missing roots over E force a transposition in the global action.
The long prime establishes primitivity, not the transposition. -/
theorem symmetric_of_two_missing {E : Type} [Field E] [Algebra ℚ E]
    (f : ℚ[X]) (hf : Irreducible f)
    (hc : Fintype.card (f.rootSet E) + 2 = f.natDegree)
    {q : ℕ} (hq : q.Prime) (hbig : f.natDegree < 2 * q)
    (hdvd : q ∣ Nat.card f.Gal) :
    Nonempty (f.Gal ≃* Perm (Fin f.natDegree)) := by
  classical
  let F := f.map (algebraMap ℚ E)
  let L := F.SplittingField
  let : IsGalois E L := IsGalois.of_separable_splitting_field
    (p := F) (hf.separable.map (f := algebraMap ℚ E))
  have hs : (f.map (algebraMap ℚ L)).Splits := by
    have h := SplittingField.splits F
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
  let : Fact ((f.map (algebraMap ℚ L)).Splits) := ⟨hs⟩
  let G := Gal.galActionHom f L
  let : MulAction.IsPretransitive f.Gal (f.rootSet L) := Gal.galAction_isPretransitive f L hf
  let : MulAction.IsPretransitive G.range (f.rootSet L) :=
    ⟨fun x y => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq f.Gal x y
      exact ⟨⟨G g, g, rfl⟩, hg⟩⟩
  have hcard : Fintype.card (f.rootSet L) = f.natDegree :=
    card_rootSet_eq_natDegree hf.separable hs
  have hGcard : Nat.card f.Gal = Nat.card G.range :=
    Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective f L)).toEquiv
  have hprim : MulAction.IsPreprimitive G.range (f.rootSet L) := by
    let : Fact q.Prime := ⟨hq⟩
    rw [hGcard] at hdvd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hdvd
    have hord : orderOf (g : Perm (f.rootSet L)) = q :=
      (orderOf_injective G.range.subtype Subtype.val_injective g).trans hg
    have hbound : Fintype.card (f.rootSet L) < 2 * q := hcard.symm ▸ hbig
    have hcyc : (g : Perm (f.rootSet L)).IsCycle :=
      Perm.isCycle_of_prime_order' (hord ▸ hq) (hord.symm ▸ hbound)
    have hsupp : (g : Perm (f.rootSet L)).support.card = q := hcyc.orderOf.symm.trans hord
    exact JordanPrimeCycle.jordan_isPreprimitive_of_long_cycle G.range hcyc g.property
      (hsupp ▸ hq) (hsupp.symm ▸ hbound)
  let i : f.rootSet E → f.rootSet L := fun y =>
    ⟨algebraMap E L y.val, (mem_rootSet_of_ne hf.ne_zero).mpr (by
      rw [aeval_algebraMap_apply, (mem_rootSet_of_ne hf.ne_zero).mp y.property, map_zero])⟩
  have hi : Function.Injective i := by
    intro x y h
    exact Subtype.ext ((algebraMap E L).injective (congrArg Subtype.val h))
  have hn : ¬ Function.Surjective i := by
    intro h
    have ht := Fintype.card_le_of_surjective i h
    omega
  obtain ⟨x, hx⟩ := not_forall.mp hn
  have hmov : ¬ ∀ σ : Gal(L/E), σ x.val = x.val := by
    intro hall
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed x.val).mpr hall)
    have hy0 : aeval y f = 0 := by
      apply (algebraMap E L).injective
      rw [← aeval_algebraMap_apply, hy, (mem_rootSet_of_ne hf.ne_zero).mp x.property, map_zero]
    exact hx ⟨⟨y, (mem_rootSet_of_ne hf.ne_zero).mpr hy0⟩, Subtype.ext hy⟩
  obtain ⟨σ, hσ⟩ := not_forall.mp hmov
  let g := Gal.restrict f L (σ.restrictScalars ℚ)
  have hact (y : f.rootSet L) : (G g y).val = σ y.val :=
    Gal.galActionHom_restrict f L (σ.restrictScalars ℚ) y
  have hne : G g ≠ 1 := by
    intro h
    exact hσ ((hact x).symm.trans (by rw [h]; rfl))
  have hfix (y : f.rootSet E) : i y ∉ (G g).support := by
    rw [Perm.notMem_support]
    apply Subtype.ext
    rw [hact]
    exact σ.commutes y.val
  have hle : (G g).support.card ≤ 2 := by
    have hsub : Finset.univ.image i ⊆ (G g).supportᶜ := by
      intro z hz
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_compl.mpr (hfix y)
    have h := Finset.card_le_card hsub
    rw [Finset.card_compl, Finset.card_image_of_injective _ hi, Finset.card_univ] at h
    have hc' := Finset.card_le_univ (G g).support
    omega
  have hswap : (G g).IsSwap := by
    rw [← Perm.card_support_eq_two]
    have h1 := (G g).card_support_ne_one
    have h0 : (G g).support.card ≠ 0 := fun h =>
      hne (Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp h))
    omega
  have htop : G.range = ⊤ :=
    Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim (G g) hswap ⟨g, rfl⟩
  exact ⟨(MulEquiv.ofBijective G ⟨Gal.galActionHom_injective f L,
    MonoidHom.range_eq_top.mp htop⟩).trans (Fintype.equivFinOfCardEq hcard).permCongrHom⟩

end Yamamura.Research.SmallLift

