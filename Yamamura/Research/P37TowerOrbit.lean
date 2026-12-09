module

public import Yamamura.Research.P37TowerRootValues
public import Yamamura.Research.P37CriticalGeometry
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import all Yamamura.Research.RamifiedSplitPadic
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset
open scoped Yamamura.Research.P37SplitSeed NNReal Classical

namespace Yamamura.Research.P37TowerOrbit

open P37SplitSeed P37TowerScalar P37TowerRootValues P37CriticalGeometry
open RamifiedActualDifference RamifiedSplitPadic

local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => (((37 : ℕ) : E))

def orbitPoint (r : ℕ) (η : E) (ij : Fin 9 × Fin (37^r)) : E :=
  intToAlgCl 37 (root ij.1)*η^ij.2.val

private theorem root_pow_q (r : ℕ) (i : Fin 9) : (root i)^(37^r)=root i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',pow_mul,root_pow_37 (root_pow i),ih]

theorem orbit_point_q {r : ℕ} {η : E} (hη : η^(37^r)=1) (ij : Fin 9 × Fin (37^r)) :
    orbitPoint r η ij ^ (37^r) = intToAlgCl 37 (root ij.1) := by
  rw [orbitPoint,mul_pow,← map_pow,root_pow_q,← pow_mul,Nat.mul_comm,pow_mul,hη,one_pow,mul_one]

theorem orbit_point_N {r : ℕ} {η : E} (hη : η^(37^r)=1) (ij : Fin 9 × Fin (37^r)) :
    orbitPoint r η ij ^ (9*37^r) = 1 := by
  rw [Nat.mul_comm,pow_mul,orbit_point_q hη,← map_pow,root_pow,map_one]

private theorem int_embedding_injective : Function.Injective (intToAlgCl 37) := by
  unfold intToAlgCl
  exact (algebraMap ℚ_[37] E).injective.comp (fun a b h => Subtype.ext h)

theorem orbit_injective {r : ℕ} {η : E} (hη : IsPrimitiveRoot η (37^r)) :
    Function.Injective (orbitPoint r η) := by
  intro a b he
  have h := congrArg (fun z : E => z^(37^r)) he
  rw [orbit_point_q hη.pow_eq_one,orbit_point_q hη.pow_eq_one] at h
  have hi := root_injective (int_embedding_injective h)
  have hn : intToAlgCl 37 (root b.1) ≠ 0 := by
    intro hz
    have hh : (intToAlgCl 37 (root b.1))^9 = 1 := by rw [←map_pow,root_pow,map_one]
    simp [hz] at hh
  have hh : η^a.2.val = η^b.2.val := by
    apply mul_left_cancel₀ hn
    simpa only [orbitPoint,hi] using he
  exact Prod.ext hi (Fin.ext (hη.pow_inj a.2.isLt b.2.isLt hh))

private theorem root_one_implies_base_zero {r : ℕ} {η : E}
    (hη : η^(37^r)=1) {ij : Fin 9 × Fin (37^r)} (he : orbitPoint r η ij = 1) :
    ij.1 = 0 := by
  have hh := congrArg (fun z : E => z^(37^r)) he
  rw [orbit_point_q hη,one_pow,← (intToAlgCl 37).map_one,← root0] at hh
  exact root_injective (int_embedding_injective hh)

private theorem all_power_roots {r : ℕ} {η : E} (hη : IsPrimitiveRoot η (37^r)) :
    ((X^(9*37^r)-1 : E[X]).roots.toFinset) = univ.image (orbitPoint r η) := by
  classical
  let F : E[X] := X^(9*37^r)-1
  have hd : F.natDegree=9*37^r := by
    simpa only [F,C_1] using (natDegree_X_pow_sub_C (n := 9*37^r) (1:E))
  have hg : F ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    have hh : 0 < 9*37^r := by positivity
    omega
  have hsub : univ.image (orbitPoint r η) ⊆ F.roots.toFinset := by
    intro z hz
    obtain ⟨ij,hi,rfl⟩ := mem_image.mp hz
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hg).mpr
    change F.eval (orbitPoint r η ij) = 0
    simp [F,orbit_point_N hη.pow_eq_one]
  symm
  apply eq_of_subset_of_card_le hsub
  calc
    _ ≤ F.roots.card := Multiset.toFinset_card_le _
    _ ≤ 9*37^r := hd ▸ card_roots' F
    _ = _ := by rw [card_image_of_injective _ (orbit_injective hη),card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin]

/-- Reindex every critical root by its prime-to-p/ramified pair,
omitting precisely the points which evaluate to 1. -/
theorem geom_roots_as_pairs {r : ℕ} {η : E} (hη : IsPrimitiveRoot η (37^r)) :
    (geom E (9*37^r)).roots.toFinset =
      (univ.filter (fun ij : Fin 9 × Fin (37^r) => orbitPoint r η ij ≠ 1)).image
        (orbitPoint r η) := by
  classical
  have hN : 0 < 9*37^r := by positivity
  let F : E[X] := X^(9*37^r)-1
  have hf : F ≠ 0 := by
    have hd : F.natDegree=9*37^r := by
      simpa only [F,C_1] using (natDegree_X_pow_sub_C (n := 9*37^r) (1:E))
    intro hz
    rw [hz,natDegree_zero] at hd
    omega
  ext z
  simp only [Multiset.mem_toFinset, mem_roots (geom_monic hN).ne_zero,
    geom_isRoot_iff hN,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hz,hz1⟩
    have h : z ∈ F.roots.toFinset := by
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hf).mpr
      change F.eval z=0
      simp [F,hz]
    rw [show F.roots.toFinset = univ.image (orbitPoint r η) from all_power_roots hη] at h
    obtain ⟨ij,hi,rfl⟩ := mem_image.mp h
    exact ⟨ij,hz1,rfl⟩
  · rintro ⟨ij,hne,rfl⟩
    exact ⟨orbit_point_N hη.pow_eq_one ij,hne⟩

/-- The valuation of the normalized whole critical product is exactly
the valuation of 37 raised to 37^r. -/
theorem normalized_critical_product_valuation (r : ℕ) (hr : 2≤r) :
    v ((geom E (9*37^r)).roots.map (normalizedTargetValue 37 r (9*37^r))).prod =
      (v P)^(37^r) := by
  classical
  let q := 37^r
  have hq : q ≠ 0 := by dsimp [q]; positivity
  let _ : NeZero (q : E) := ⟨Nat.cast_ne_zero.mpr hq⟩
  obtain ⟨η,hη⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E q
  have hrts := geom_roots_as_pairs hη
  have hnd := Polynomial.nodup_roots (geom_separable (K := E) (N := 9*37^r) (by positivity))
  have hprod :
      (∏ x ∈ (geom E (9*37^r)).roots.toFinset, normalizedTargetValue 37 r (9*37^r) x) =
        ((geom E (9*37^r)).roots.map (normalizedTargetValue 37 r (9*37^r))).prod := by
    change (Multiset.map _ (geom E (9*37^r)).roots.dedup).prod = _
    rw [hnd.dedup]
  rw [← hprod,map_prod,hrts,prod_image
    (fun a ha b hb he => orbit_injective hη he),prod_filter]
  have hterm (i : Fin 9) (j : Fin q) :
      (if orbitPoint r η (i,j) ≠ 1 then
          v (normalizedTargetValue 37 r (9*37^r) (orbitPoint r η (i,j))) else 1) =
        if i=6 then v P else 1 := by
    by_cases h : orbitPoint r η (i,j) = 1
    · have hi := root_one_implies_base_zero hη.pow_eq_one h
      change i = 0 at hi
      subst i
      simp [h]
    · rw [ite_eq_left h]
      have hp : (η^j.val)^(37^r) = 1 := by
        rw [← pow_mul,Nat.mul_comm,pow_mul,hη.pow_eq_one,one_pow]
      exact fiber_valuation r hr i _ hp
  rw [← univ_product_univ,prod_product]
  simp_rw [hterm,prod_const,card_univ,Fintype.card_fin]
  rw [show (∏ i : Fin 9, (if i=6 then v P else 1)^q) =
      ∏ i : Fin 9, if i=6 then (v P)^q else 1 by
    refine prod_congr rfl fun i hi => ?_
    split <;> simp]
  simp [q]

end Yamamura.Research.P37TowerOrbit
