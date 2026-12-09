module

public import Yamamura.Research.SplitTowerFibers
public import Yamamura.Research.P37CriticalGeometry
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import all Yamamura.Research.RamifiedSplitPadic
import Mathlib.Tactic.Ring

public noncomputable section

open Polynomial Finset
open scoped NNReal Classical

namespace Yamamura.Research.SplitTowerOrbit

open SplitTowerScalar SplitTowerFibers P37CriticalGeometry
open RamifiedActualDifference RamifiedSplitPadic

/-- Exact algebraic input for a fully split shallow seed. -/
structure Seed (p m : ℕ) [Fact p.Prime] where
  positive : 0<m
  lt : m<p
  split : m∣p-1
  root : Fin m → ℤ_[p]
  injective : Function.Injective root
  root_pow : ∀ i, (root i)^m=1
  identity : Fin m
  identity_eq : root identity=1
  identity_unit : PadicInt.toZMod (harmonicSeed m (root identity)) ≠ 0
  residue_nonzero : ∀ i, PadicInt.toZMod (root i) ≠ 0
  nonidentity : ∀ i≠identity, PadicInt.toZMod (root i) ≠ 1
  shallow : ∀ i≠identity, PadicInt.toZModPow 2 (harmonicSeed m (root i)) ≠ 0

variable {p m : ℕ} [Fact p.Prime] (S : Seed p m)

local notation "E" => (PadicAlgCl p)
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((p : ℕ) : E)

@[expose] def exceptionalCount : ℕ :=
  ((univ : Finset (Fin m)).filter (fun i => PadicInt.toZMod (harmonicSeed m (S.root i))=0)).card

def orbitPoint (r : ℕ) (η : E) (ij : Fin m × Fin (p^r)) : E :=
  intToAlgCl p (S.root ij.1)*η^ij.2.val

private theorem root_pow_q (r : ℕ) (i : Fin m) : (S.root i)^(p^r)=S.root i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',pow_mul,SplitTowerScalar.split_root_pow S.split (S.root_pow i),ih]

theorem orbit_point_q {r : ℕ} {η : E} (hη : η^(p^r)=1) (ij : Fin m × Fin (p^r)) :
    orbitPoint S r η ij ^ (p^r) = intToAlgCl p (S.root ij.1) := by
  rw [orbitPoint,mul_pow,← map_pow,root_pow_q S,← pow_mul,Nat.mul_comm,pow_mul,hη,one_pow,mul_one]

theorem orbit_point_N {r : ℕ} {η : E} (hη : η^(p^r)=1) (ij : Fin m × Fin (p^r)) :
    orbitPoint S r η ij ^ (m*p^r) = 1 := by
  rw [Nat.mul_comm,pow_mul,orbit_point_q S hη,← map_pow,S.root_pow,map_one]

private theorem int_embedding_injective : Function.Injective (intToAlgCl p) := by
  unfold intToAlgCl
  exact (algebraMap ℚ_[p] E).injective.comp (fun a b h => Subtype.ext h)

theorem orbit_injective {r : ℕ} {η : E} (hη : IsPrimitiveRoot η (p^r)) :
    Function.Injective (orbitPoint S r η) := by
  intro a b he
  have h := congrArg (fun z : E => z^(p^r)) he
  rw [orbit_point_q S hη.pow_eq_one,orbit_point_q S hη.pow_eq_one] at h
  have hi := S.injective (int_embedding_injective h)
  have hn : intToAlgCl p (S.root b.1) ≠ 0 := by
    intro hz
    have hh : (intToAlgCl p (S.root b.1))^m = 1 := by rw [←map_pow,S.root_pow,map_one]
    simp [hz,zero_pow S.positive.ne'] at hh
  have hh : η^a.2.val = η^b.2.val := by
    apply mul_left_cancel₀ hn
    simpa only [orbitPoint,hi] using he
  exact Prod.ext hi (Fin.ext (hη.pow_inj a.2.isLt b.2.isLt hh))

private theorem root_one_implies_base_zero {r : ℕ} {η : E}
    (hη : η^(p^r)=1) {ij : Fin m × Fin (p^r)} (he : orbitPoint S r η ij = 1) :
    ij.1 = S.identity := by
  have hh := congrArg (fun z : E => z^(p^r)) he
  rw [orbit_point_q S hη,one_pow,← (intToAlgCl p).map_one,← S.identity_eq] at hh
  exact S.injective (int_embedding_injective hh)

private theorem all_power_roots {r : ℕ} {η : E} (hη : IsPrimitiveRoot η (p^r)) :
    ((X^(m*p^r)-1 : E[X]).roots.toFinset) = univ.image (orbitPoint S r η) := by
  classical
  let F : E[X] := X^(m*p^r)-1
  have hd : F.natDegree=m*p^r := by
    simpa only [F,C_1] using (natDegree_X_pow_sub_C (n := m*p^r) (1:E))
  have hg : F ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    have hh : 0 < m*p^r := Nat.mul_pos S.positive (pow_pos (Fact.out : p.Prime).pos _)
    omega
  have hsub : univ.image (orbitPoint S r η) ⊆ F.roots.toFinset := by
    intro z hz
    obtain ⟨ij,hi,rfl⟩ := mem_image.mp hz
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hg).mpr
    change F.eval (orbitPoint S r η ij) = 0
    simp [F,orbit_point_N S hη.pow_eq_one]
  symm
  apply eq_of_subset_of_card_le hsub
  calc
    _ ≤ F.roots.card := Multiset.toFinset_card_le _
    _ ≤ m*p^r := hd ▸ card_roots' F
    _ = _ := by rw [card_image_of_injective _ (orbit_injective S hη),card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin]

/-- Reindex every critical root by its prime-to-p/ramified pair,
omitting precisely the points which evaluate to 1. -/
theorem geom_roots_as_pairs {r : ℕ} {η : E} (hη : IsPrimitiveRoot η (p^r)) :
    (geom E (m*p^r)).roots.toFinset =
      (univ.filter (fun ij : Fin m × Fin (p^r) => orbitPoint S r η ij ≠ 1)).image
        (orbitPoint S r η) := by
  classical
  have hN : 0 < m*p^r := Nat.mul_pos S.positive (pow_pos (Fact.out : p.Prime).pos _)
  let F : E[X] := X^(m*p^r)-1
  have hf : F ≠ 0 := by
    have hd : F.natDegree=m*p^r := by
      simpa only [F,C_1] using (natDegree_X_pow_sub_C (n := m*p^r) (1:E))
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
    rw [show F.roots.toFinset = univ.image (orbitPoint S r η) from all_power_roots S hη] at h
    obtain ⟨ij,hi,rfl⟩ := mem_image.mp h
    exact ⟨ij,hz1,rfl⟩
  · rintro ⟨ij,hne,rfl⟩
    exact ⟨orbit_point_N S hη.pow_eq_one ij,hne⟩


/-- The whole normalized critical product for a generic fully split seed. -/
theorem critical_product_valuation (h3 : 3≤p) (r : ℕ) (hr : 2≤r) :
    v ((geom E (m*p^r)).roots.map (normalizedTargetValue p r (m*p^r))).prod =
      (v P)^((exceptionalCount S)*p^r) := by
  let q := p^r
  have hp : p.Prime := Fact.out
  have hq : q ≠ 0 := pow_ne_zero _ hp.ne_zero
  let _ : NeZero (q : E) := ⟨Nat.cast_ne_zero.mpr hq⟩
  obtain ⟨η,hη⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E q
  have hrts := geom_roots_as_pairs S hη
  have hN : 0<m*p^r := Nat.mul_pos S.positive (pow_pos hp.pos _)
  have hnd := Polynomial.nodup_roots (geom_separable (K := E) hN)
  have hprod :
      (∏ x ∈ (geom E (m*p^r)).roots.toFinset, normalizedTargetValue p r (m*p^r) x) =
        ((geom E (m*p^r)).roots.map (normalizedTargetValue p r (m*p^r))).prod := by
    change (Multiset.map _ (geom E (m*p^r)).roots.dedup).prod = _
    rw [hnd.dedup]
  rw [← hprod,map_prod,hrts,prod_image
    (fun a ha b hb he => orbit_injective S hη he),prod_filter]
  have hterm (i : Fin m) (j : Fin q) :
      (if orbitPoint S r η (i,j) ≠ 1 then
          v (normalizedTargetValue p r (m*p^r) (orbitPoint S r η (i,j))) else 1) =
        if PadicInt.toZMod (harmonicSeed m (S.root i))=0 then v P else 1 := by
    by_cases h : orbitPoint S r η (i,j) = 1
    · have hi := root_one_implies_base_zero S hη.pow_eq_one h
      change i=S.identity at hi
      subst i
      simp [h,S.identity_unit]
    · rw [ite_eq_left h]
      have ht : (η^j.val)^(p^r)=1 := by
        rw [←pow_mul,Nat.mul_comm,pow_mul,hη.pow_eq_one,one_pow]
      by_cases hi : i=S.identity
      · subst i
        have hbase := scalar_unit_of_seed_unit S.lt S.split (by omega : 1≤r)
          (S.root S.identity) (S.root_pow _) S.identity_unit
        rw [S.identity_eq,map_one] at hbase
        have hu : PadicInt.toZMod (harmonicSeed m (1:ℤ_[p])) ≠ 0 := by
          simpa only [S.identity_eq] using S.identity_unit
        simp only [orbitPoint,S.identity_eq,map_one,one_mul,ite_eq_right hu]
        exact identity_fiber m r _ ht hbase
      · exact nonidentity_fiber h3 S.lt S.split
          (fun hd => (Nat.not_le_of_lt S.lt) (Nat.le_of_dvd S.positive hd))
          hr (S.root i) (S.root_pow i) (S.residue_nonzero i) (S.nonidentity i hi)
          (S.shallow i hi) _ ht
  rw [← univ_product_univ,prod_product]
  simp_rw [hterm,prod_const,card_univ,Fintype.card_fin]
  rw [show (∏ i : Fin m, (if PadicInt.toZMod (harmonicSeed m (S.root i))=0 then v P else 1)^q) =
      ∏ i : Fin m, if PadicInt.toZMod (harmonicSeed m (S.root i))=0 then (v P)^q else 1 by
    refine prod_congr rfl fun i hi => ?_
    split <;> simp]
  rw [← prod_filter,prod_const,exceptionalCount,← pow_mul]
  simp [q,Nat.mul_comm]

end Yamamura.Research.SplitTowerOrbit
