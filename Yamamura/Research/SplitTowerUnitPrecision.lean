module

public import Yamamura.Research.SplitTowerDiscriminant
import all Yamamura.Research.RamifiedSplitPadic
import all Yamamura.Research.SplitTowerOrbit
import all Yamamura.Research.SplitTowerDiscriminant

public noncomputable section

open Polynomial Finset
open scoped NNReal Classical

namespace Yamamura.Research.SplitTowerUnitPrecision

open P37SplitSeed P37CriticalGeometry SplitTowerOrbit SplitTowerScalar SplitTowerFibers
open RamifiedActualDifference RamifiedSplitPadic SplitTowerDiscriminant

theorem prod_sub_lt_of_relative {K Γ ι : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (s : Finset ι) (a b : ι → K)
    (h : ∀ i ∈ s, v (a i-b i) < v (b i)) :
    v ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) < v (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := h i (mem_insert_self _ _)
    have hs := ih (fun j hj => h j (mem_insert_of_mem hj))
    have he : v (a i) = v (b i) := by
      rw [show a i = b i + (a i-b i) by ring]
      exact Valuation.map_add_eq_of_lt_left v hi'
    rw [prod_insert hi,prod_insert hi,map_mul,
      show a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j) =
        a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) +
          (a i-b i) * (∏ j ∈ s, b j) by ring]
    apply (Valuation.map_add v _ _).trans_lt
    rw [max_lt_iff,map_mul,map_mul,he]
    exact ⟨mul_lt_mul_of_pos_left hs (zero_le.trans_lt hi'),
      mul_lt_mul_of_pos_right hi' (zero_le.trans_lt hs)⟩

variable {p m : ℕ} [Fact p.Prime] (S : Seed p m)

local notation "E" => (PadicAlgCl p)
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((p : ℕ) : E)

private theorem vint_le_one (a : ℤ_[p]) : v (intToAlgCl p a) ≤ 1 :=
  intToAlgCl_integral p a

private theorem vp_pos : 0 < v P := by
  rw [PadicAlgCl.valuation_p]
  exact one_div_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

private theorem diff_le_of_dvd (k : ℕ) (a b : ℤ_[p])
    (h : ((p : ℤ_[p])^k) ∣ a-b) :
    v (intToAlgCl p a-intToAlgCl p b) ≤ (v P)^k := by
  obtain ⟨c,hc⟩ := h
  rw [← map_sub,hc,map_mul,map_pow,map_natCast,map_mul,map_pow]
  exact mul_le_of_le_one_right' (vint_le_one c)

private theorem harmonic_v (i : Fin m) :
    v (intToAlgCl p (harmonicSeed m (S.root i))) =
      if PadicInt.toZMod (harmonicSeed m (S.root i))=0 then v P else 1 := by
  let a := harmonicSeed m (S.root i)
  change v (intToAlgCl p a) = if PadicInt.toZMod a=0 then v P else 1
  by_cases hz : PadicInt.toZMod a=0
  · have hi : i≠S.identity := fun h => S.identity_unit (h ▸ hz)
    obtain ⟨b,hb⟩ := (red_zero_iff_dvd a).mp hz
    have hbu : PadicInt.toZMod b≠0 := by
      intro hn
      obtain ⟨c,hc⟩ := (red_zero_iff_dvd b).mp hn
      apply S.shallow i hi
      exact (redPow_zero_iff_dvd 2 a).2 ⟨c,by rw [hb,hc,pow_two,mul_assoc]⟩
    rw [ite_eq_left hz,hb,map_mul,map_natCast,map_mul,vint_unit (isUnit_of_red_ne_zero hbu),mul_one]
  · rw [ite_eq_right hz,vint_unit (isUnit_of_red_ne_zero hz)]

theorem orbit_harmonic_precision (hp3 : 3≤p) (r : ℕ) (hr : 2≤r)
    (η : E) (hη : η^(p^r)=1) (i : Fin m) :
    let a := intToAlgCl p (harmonicSeed m (S.root i))
    v (normalizedTargetValue p r (m*p^r) (intToAlgCl p (S.root i)*η)-a) < v a := by
  dsimp only
  let w := S.root i
  let F : E → E := normalizedTargetValue p r (m*p^r)
  have he := actual_scalar S.lt r w (split_root_pow S.split (S.root_pow i))
  change F (intToAlgCl p w) = _ at he
  have hsum : F (intToAlgCl p w*η) - intToAlgCl p (harmonicSeed m w) =
      (F (intToAlgCl p w*η) - F (intToAlgCl p w)) +
        (F (intToAlgCl p w) - intToAlgCl p (harmonicSeed m w)) := by ring
  change v (F (intToAlgCl p w*η)-intToAlgCl p (harmonicSeed m w)) < _
  rw [hsum]
  apply (Valuation.map_add v _ _).trans_lt
  rw [max_lt_iff,harmonic_v S i]
  by_cases hi : i=S.identity
  · have hw : w=1 := by rw [show w=S.root i from rfl,hi,S.identity_eq]
    have hz : PadicInt.toZMod (harmonicSeed m (S.root i))≠0 := hi.symm ▸ S.identity_unit
    rw [ite_eq_right hz]
    constructor
    · have hh := identity_fiber_precision m r η hη
      simpa only [F,hw,map_one,one_mul] using (hh.trans_lt (vp_lt_one (p := p)))
    · rw [he]
      have hd : (p : ℤ_[p]) ∣ scalar m r w-harmonicSeed m w := by
        apply (red_zero_iff_dvd _).mp
        rw [map_sub,scalar_red m r (by omega),sub_self]
      exact (diff_le_of_dvd 1 _ _ (by simpa using hd)).trans_lt
        (by simpa using vp_lt_one (p := p))
  · have hm : ¬p∣m := fun hd => (Nat.not_le_of_lt S.lt) (Nat.le_of_dvd S.positive hd)
    have hdiff := nonidentity_fiber_precision hp3 hm w (S.root_pow i)
      (S.residue_nonzero i) (S.nonidentity i hi) η hη
    have hscalar := scalar_redPow m r hr w (S.root_pow i) (S.nonidentity i hi)
    have hd : ((p : ℤ_[p])^2) ∣ scalar m r w-harmonicSeed m w := by
      apply (redPow_zero_iff_dvd 2 _).mp
      rw [map_sub,hscalar,sub_self]
    have hp2 : (v P)^2 < if PadicInt.toZMod (harmonicSeed m (S.root i))=0 then v P else 1 := by
      have hh : (v P)^2 < v P := by
        rw [pow_two]
        exact mul_lt_of_lt_one_right (vp_pos (p := p)) (vp_lt_one (p := p))
      split
      · exact hh
      · exact hh.trans (vp_lt_one (p := p))
    exact ⟨hdiff.trans_lt hp2,by rw [he]; exact (diff_le_of_dvd 2 _ _ hd).trans_lt hp2⟩


/-- The prime-to-p seed product with the identity term omitted. -/
def nonidentityHarmonic : ℤ_[p] :=
  ∏ i ∈ (univ.erase S.identity), harmonicSeed m (S.root i)

def harmonicReference (r : ℕ) : ℤ_[p] :=
  (harmonicSeed m (S.root S.identity))^(p^r-1) * (nonidentityHarmonic S)^(p^r)

theorem orbitPoint_eq_one_iff {r : ℕ} {η : E} (hη : IsPrimitiveRoot η (p^r))
    (j0 : Fin (p^r)) (hj0 : j0.val=0) (ij : Fin m × Fin (p^r)) :
    orbitPoint S r η ij = 1 ↔ ij=(S.identity,j0) := by
  have he : orbitPoint S r η (S.identity,j0) = 1 := by
    simp [orbitPoint,S.identity_eq,hj0]
  rw [←he]
  exact (orbit_injective S hη).eq_iff

theorem criticalProduct_precision (hp3 : 3≤p) (r : ℕ) (hr : 2≤r) :
    let b := intToAlgCl p (harmonicReference S r)
    v (((geom E (m*p^r)).roots.map (normalizedTargetValue p r (m*p^r))).prod-b) < v b := by
  dsimp only
  let q := p^r
  have hp : p.Prime := Fact.out
  have hq : 0<q := pow_pos hp.pos _
  let j0 : Fin q := ⟨0,hq⟩
  let _ : NeZero (q : E) := ⟨Nat.cast_ne_zero.mpr hq.ne'⟩
  obtain ⟨η,hη⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E q
  let A := (univ : Finset (Fin m × Fin q)).erase (S.identity,j0)
  let f : E → E := normalizedTargetValue p r (m*p^r)
  have hN : 0<m*p^r := Nat.mul_pos S.positive hq
  have hnd := Polynomial.nodup_roots (geom_separable (K := E) hN)
  have hprod : (∏ x ∈ (geom E (m*p^r)).roots.toFinset, f x) =
      ((geom E (m*p^r)).roots.map f).prod := by
    change (Multiset.map _ (geom E (m*p^r)).roots.dedup).prod = _
    rw [hnd.dedup]
  have hset : (geom E (m*p^r)).roots.toFinset = A.image (orbitPoint S r η) := by
    rw [geom_roots_as_pairs S hη]
    congr 1
    ext ij
    simp [A,orbitPoint_eq_one_iff S hη j0 rfl ij]
  let H (i : Fin m) := harmonicSeed m (S.root i)
  have hbase : (∏ ij ∈ A,H ij.1) = harmonicReference S r := by
    let B := ({S.identity} : Finset (Fin m)) ×ˢ ((univ : Finset (Fin q)).erase j0)
    let C := ((univ : Finset (Fin m)).erase S.identity) ×ˢ (univ : Finset (Fin q))
    have hdis : Disjoint B C := by
      rw [disjoint_left]
      intro ⟨i,j⟩
      simp [B,C,eq_comm]
    have hA : A=B∪C := by
      ext ⟨i,j⟩
      by_cases h : i=S.identity
      · subst i
        simp [A,B,C]
      · simp [A,B,C,h]
    rw [hA,prod_union hdis,prod_product,prod_product]
    simp only [prod_singleton,prod_const,card_univ,Fintype.card_fin]
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      prod_pow, harmonicReference,nonidentityHarmonic]
  rw [← hprod,hset,prod_image (fun a _ b _ hab => orbit_injective S hη hab),
    ← hbase,map_prod]
  apply prod_sub_lt_of_relative
  intro ⟨i,j⟩ _
  have ht : (η^j.val)^(p^r)=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hη.pow_eq_one,one_pow]
  exact orbit_harmonic_precision S hp3 r hr _ ht i

theorem criticalResultant_precision (hp3 : 3≤p) (r : ℕ) (hr : 2≤r) :
    let b := intToAlgCl p (harmonicReference S r)
    v ((SplitTowerDiscriminant.criticalResultant p m r : E)-b) < v b := by
  dsimp only
  let N := m*p^r
  let φ := Rat.castHom E
  have h2 := degree_ge_two S r hr
  have h0 : 0<N := by omega
  have hdeg : ((SplitTowerDiscriminant.normalizedPoly p m r).map φ).natDegree ≤ N := by
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [natDegree_map_eq_of_injective φ.injective,SplitTowerDiscriminant.normalizedPoly,
      natDegree_C_mul (pow_ne_zero _ hp),target_natDegree h2]
  change v (φ (resultant (geom ℚ N) (SplitTowerDiscriminant.normalizedPoly p m r) (N-1) N)-_) < _
  rw [← resultant_map_map,geom_map,← geom_natDegree (K := E) h0,
    resultant_eq_prod_eval _ _ _ hdeg (IsAlgClosed.splits _),
    (geom_monic (K := E) h0).leadingCoeff,one_pow,one_mul]
  have heval : ((SplitTowerDiscriminant.normalizedPoly p m r).map φ).eval =
      normalizedTargetValue p r N := by
    funext z
    simp [normalizedTargetValue,SplitTowerDiscriminant.normalizedPoly,φ,N]
  rw [heval]
  exact criticalProduct_precision S hp3 r hr

end Yamamura.Research.SplitTowerUnitPrecision
