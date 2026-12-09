module

public import Yamamura.Research.RamifiedWildIdentity
public import Yamamura.Research.SplitTowerSquareClass
import all Yamamura.Research.SplitTowerDiscriminant
import all Yamamura.Research.SplitTowerSquareClass
import all Yamamura.Research.RamifiedShallowPrecision

public noncomputable section

open Polynomial Finset
open scoped NNReal Classical

namespace Yamamura.Research.RamifiedShallowSquareClass

open P37CriticalGeometry SplitTowerDiscriminant SplitTowerSquareClass SplitTowerUnitPrecision
open RamifiedShallowPrecision RamifiedSplitPadic RamifiedActualDifference

variable {p : ℕ} [Fact p.Prime]
local notation "E" => PadicAlgCl p
local notation "v" => (Valued.v : Valuation E ℝ≥0)
local notation "P" => ((p : ℕ) : E)

private theorem root_v_one {z : E} {n : ℕ} (hn : n≠0) (hz : z^n=1) : v z=1 := by
  have h := congrArg v hz
  rw [map_pow,map_one] at h
  exact (pow_eq_one_iff_of_nonneg zero_le hn).mp h

/-- Enumerate the nonidentity critical roots by the injective root
parameter on a finite index set of exactly the expected size. -/
private theorem geom_roots_indexed {ι : Type*} {N : ℕ} (hN : 0<N)
    (I : Finset ι) (f : ι → E) (hf : Function.Injective f)
    (hcard : I.card = N)
    (hpow : ∀ i ∈ I, (f i)^N = 1) :
    (geom E N).roots.toFinset = (I.filter (fun i => f i≠1)).image f := by
  let F : E[X] := X^N-1
  have hd : F.natDegree=N := by simpa only [F,C_1] using (natDegree_X_pow_sub_C (n := N) (1:E))
  have hn : F ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  have hall : F.roots.toFinset = I.image f := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hn).mpr
      change F.eval (f i)=0
      simp [F,hpow i hi]
    · exact (Multiset.toFinset_card_le _).trans (by
        rw [card_image_of_injective _ hf,hcard,← hd]
        exact card_roots' _)
  ext z
  simp only [Multiset.mem_toFinset,mem_roots (geom_monic hN).ne_zero,geom_isRoot_iff hN,
    mem_image,mem_filter]
  constructor
  · rintro ⟨hz,hz1⟩
    have hh : z ∈ F.roots.toFinset := by
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hn).mpr
      change F.eval z=0
      simp [F,hz]
    rw [hall] at hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact ⟨i,⟨hi,hz1⟩,rfl⟩
  · rintro ⟨i,⟨hi,h1⟩,rfl⟩
    exact ⟨hpow i hi,h1⟩

private theorem geom_product_finset {N : ℕ} (hN : 0<N) (f : E → E) :
    ((geom E N).roots.map f).prod = ∏ z ∈ (geom E N).roots.toFinset, f z := by
  have hnd := Polynomial.nodup_roots (geom_separable (K := E) hN)
  change _ = (Multiset.map _ (geom E N).roots.dedup).prod
  rw [hnd.dedup]

private theorem seed_power_indexed {m : ℕ} (hm : 0<m) {ξ : E} (hξ : IsPrimitiveRoot ξ m) :
    ((geom E m).roots.map (harmonicValue (p := p) m)).prod =
      ∏ i ∈ ((univ : Finset (Fin m)).erase ⟨0,hm⟩), harmonicValue m (ξ^i.val) := by
  have hinj : Function.Injective (fun i : Fin m => ξ^i.val) := fun a b h =>
    Fin.ext (hξ.pow_inj a.isLt b.isLt h)
  have he := geom_roots_indexed hm (univ : Finset (Fin m)) _ hinj (by simp)
    (fun i hi => by rw [← pow_mul,Nat.mul_comm,pow_mul,hξ.pow_eq_one,one_pow])
  rw [geom_product_finset hm,he,prod_image (fun i _ j _ h => hinj h)]
  apply prod_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_erase]
  have h0 : ξ^(⟨0,hm⟩ : Fin m).val=1 := by simp
  rw [← h0]
  simpa only [and_true] using (hinj.eq_iff (a := i) (b := (⟨0,hm⟩ : Fin m))).not

private theorem primitive_pair_power {m q : ℕ} {ξ η : E}
    (hη : IsPrimitiveRoot η q) (ij : Fin m × Fin q) :
    (ξ^ij.1.val*η^ij.2.val)^q=(ξ^q)^ij.1.val := by
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm ij.1.val q,
    Nat.mul_comm ij.2.val q,pow_mul η,hη.pow_eq_one,one_pow,mul_one,pow_mul ξ]

private theorem primitive_pair_injective {m q : ℕ} {ξ η : E}
    (hξ : IsPrimitiveRoot ξ m) (hη : IsPrimitiveRoot η q) (hq : q.Coprime m) (hm : 0<m) :
    Function.Injective (fun ij : Fin m × Fin q => ξ^ij.1.val*η^ij.2.val) := by
  intro a b he
  have hh := congrArg (fun z : E => z^q) he
  change (ξ^a.1.val*η^a.2.val)^q=(ξ^b.1.val*η^b.2.val)^q at hh
  rw [primitive_pair_power hη,primitive_pair_power hη] at hh
  have hi : a.1=b.1 := Fin.ext ((hξ.pow_of_coprime q hq).pow_inj a.1.isLt b.1.isLt hh)
  have hξ0 : ξ≠0 := hξ.ne_zero (by omega)
  have he' : η^a.2.val = η^b.2.val :=
    mul_left_cancel₀ (pow_ne_zero _ hξ0) (by simpa only [hi] using he)
  exact Prod.ext hi (Fin.ext (hη.pow_inj a.2.isLt b.2.isLt he'))

private theorem pair_reference {m q : ℕ} (hm : 0<m) (hq : 0<q)
    (H : Fin m → E) :
    (∏ ij ∈ (univ : Finset (Fin m × Fin q)).erase (⟨0,hm⟩,⟨0,hq⟩),H ij.1) =
      H ⟨0,hm⟩^(q-1) * (∏ i ∈ (univ.erase ⟨0,hm⟩),H i)^q := by
  let i0 : Fin m := ⟨0,hm⟩
  let j0 : Fin q := ⟨0,hq⟩
  let A := (univ : Finset (Fin m × Fin q)).erase (i0,j0)
  let B := ({i0} : Finset (Fin m)) ×ˢ ((univ : Finset (Fin q)).erase j0)
  let C := ((univ : Finset (Fin m)).erase i0) ×ˢ (univ : Finset (Fin q))
  have hdis : Disjoint B C := by
    rw [disjoint_left]
    intro ⟨i,j⟩
    simp [B,C,eq_comm]
  have hA : A=B∪C := by
    ext ⟨i,j⟩
    by_cases h : i=i0
    · subst i
      simp [A,B,C]
    · simp [A,B,C,h]
  change (∏ ij ∈ A,H ij.1) = _
  rw [hA,prod_union hdis,prod_product,prod_product]
  simp only [prod_singleton,prod_const,card_univ,Fintype.card_fin]
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,prod_pow]

/-- No complete splitting is needed for the all-root comparison. -/
theorem criticalProduct_precision (m r : ℕ) (hm : 0<m) (hp3 : 3≤p) (hmp : ¬p∣m) (hr : 2≤r)
    (h1 : v P ≤ v (harmonicValue m (1:E)))
    (hshallow : ∀ z : E, z^m=1 → z≠1 → (v P)^2 < v (harmonicValue m z)) :
    let q := p^r
    let B := (harmonicValue m (1:E))^(q-1) *
      (((geom E m).roots.map (harmonicValue m)).prod)^q
    v (((geom E (m*q)).roots.map (normalizedTargetValue p r (m*q))).prod-B) < v B := by
  dsimp only
  let q := p^r
  let N := m*q
  have hp : p.Prime := Fact.out
  have hq : 0<q := pow_pos hp.pos _
  have hc : q.Coprime m := (hp.coprime_iff_not_dvd.mpr hmp).pow_left _
  let i0 : Fin m := ⟨0,hm⟩
  let j0 : Fin q := ⟨0,hq⟩
  let _ : NeZero (m : E) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  let _ : NeZero (q : E) := ⟨Nat.cast_ne_zero.mpr hq.ne'⟩
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E m
  obtain ⟨η,hη⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E q
  let F (ij : Fin m × Fin q) := ξ^ij.1.val*η^ij.2.val
  let A := (univ : Finset (Fin m × Fin q)).erase (i0,j0)
  have hinj : Function.Injective F := primitive_pair_injective hξ hη hc hm
  have hN : 0<N := Nat.mul_pos hm hq
  have hpow (ij : Fin m × Fin q) : (F ij)^N=1 := by
    change (F ij)^(m*q)=1
    rw [Nat.mul_comm m q,pow_mul,primitive_pair_power hη]
    have h : ((ξ^q)^m)=1 := by
      rw [← pow_mul,Nat.mul_comm q m,pow_mul,hξ.pow_eq_one,one_pow]
    rw [← pow_mul,Nat.mul_comm ij.1.val m,pow_mul,h,one_pow]
  have hs : (geom E N).roots.toFinset=A.image F := by
    rw [geom_roots_indexed hN (univ : Finset (Fin m × Fin q)) F hinj (by simp [N])
      (fun i _ => hpow i)]
    congr 1
    have he : F (i0,j0)=1 := by simp [F,i0,j0]
    ext ij
    simp only [A,mem_filter,mem_univ,true_and,mem_erase]
    rw [← he]
    simpa only [and_true] using (hinj.eq_iff (a := ij) (b := (i0,j0))).not
  let H (i : Fin m) := harmonicValue m ((ξ^q)^i.val)
  have hB : (∏ ij ∈ A,H ij.1) = (harmonicValue m (1:E))^(q-1) *
      (((geom E m).roots.map (harmonicValue m)).prod)^q := by
    rw [pair_reference hm hq H,seed_power_indexed hm (hξ.pow_of_coprime q hc)]
    simp [H]
  let a : E → E := normalizedTargetValue p r N
  change v (((geom E N).roots.map a).prod-_ ) < _
  rw [geom_product_finset hN,hs,prod_image (fun i _ j _ hh => hinj hh),← hB]
  apply prod_sub_lt_of_relative
  intro ij _
  have hzi := root_v_one hN.ne' (hpow ij)
  have hF : (F ij)^q = (ξ^q)^ij.1.val := primitive_pair_power hη ij
  have hH : H ij.1 = harmonicValue m ((F ij)^q) := by rw [hF]
  change v (normalizedTargetValue p r N (F ij)-H ij.1)<v (H ij.1)
  rw [hH]
  by_cases he : (F ij)^q=1
  · rw [he]
    exact (RamifiedWildIdentity.normalized_critical_near_identity hp3 m r hr (F ij) hzi.le he).trans_le h1
  · have hz : ((F ij)^q)^m=1 := by rw [←pow_mul,Nat.mul_comm q m]; exact hpow ij
    exact (normalized_critical_near_nonidentity m r hr (F ij) hzi.le hz he).trans_lt
      (hshallow _ hz he)

/-- The rational seed; no choice of roots is needed to compute it. -/
def seedHarmonicPoly (m : ℕ) : ℚ[X] :=
  ∑ j ∈ range (m+1), C ((j : ℚ)⁻¹)*X^j

def seedHarmonicAtOne (m : ℕ) : ℚ := (seedHarmonicPoly m).eval 1

def seedResultant (m : ℕ) : ℚ :=
  resultant (geom ℚ m) (seedHarmonicPoly m) (m-1) m

private theorem harmonic_natDegree (m : ℕ) : (seedHarmonicPoly m).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hh : j≤m := by have := mem_range.mp hj; omega
  exact ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow j)).trans hh

private theorem harmonic_map_eval (m : ℕ) (z : E) :
    ((seedHarmonicPoly m).map (Rat.castHom E)).eval z = harmonicValue m z := by
  simp only [seedHarmonicPoly,harmonicValue,Polynomial.map_sum,eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,eval_mul,eval_C,eval_pow,eval_X,
    map_inv₀,map_natCast,div_eq_mul_inv,mul_comm]

theorem seedHarmonicAtOne_cast (m : ℕ) :
    (seedHarmonicAtOne m : E) = harmonicValue m (1:E) := by
  rw [← harmonic_map_eval]
  simp [seedHarmonicAtOne]

theorem seedResultant_cast (m : ℕ) (hm : 0<m) :
    (seedResultant m : E) = ((geom E m).roots.map (harmonicValue m)).prod := by
  let φ := Rat.castHom E
  have hd : ((seedHarmonicPoly m).map φ).natDegree ≤ m := by
    rw [natDegree_map_eq_of_injective φ.injective]
    exact harmonic_natDegree m
  change φ (resultant (geom ℚ m) (seedHarmonicPoly m) (m-1) m) = _
  rw [← resultant_map_map,geom_map,← geom_natDegree (K := E) hm,
    resultant_eq_prod_eval _ _ _ hd (IsAlgClosed.splits _),
    (geom_monic (K := E) hm).leadingCoeff,one_pow,one_mul]
  simp_rw [show ∀ z, eval z (Polynomial.map φ (seedHarmonicPoly m)) = harmonicValue m z
    from harmonic_map_eval m]

private theorem tower_degree (m r : ℕ) (hm : 0<m) (hr : 1≤r) : 2≤ m*p^r := by
  have hp : 2≤p := (Fact.out : p.Prime).two_le
  have hpow : p≤p^r := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<p) hr
  exact (hp.trans hpow).trans (by
    simpa only [one_mul] using Nat.mul_le_mul_right (p^r) (show 1≤m from hm))

private theorem criticalResultant_cast (m r : ℕ) (hm : 0<m) (hr : 2≤r) :
    (criticalResultant p m r : E) =
      ((geom E (m*p^r)).roots.map (normalizedTargetValue p r (m*p^r))).prod := by
  let N := m*p^r
  let φ := Rat.castHom E
  have h2 := tower_degree (p := p) m r hm (by omega : 1≤r)
  have h0 : 0<N := by omega
  have hdeg : ((normalizedPoly p m r).map φ).natDegree ≤ N := by
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [natDegree_map_eq_of_injective φ.injective,normalizedPoly,
      natDegree_C_mul (pow_ne_zero _ hp),target_natDegree h2]
  change φ (resultant (geom ℚ N) (normalizedPoly p m r) (N-1) N) = _
  rw [← resultant_map_map,geom_map,← geom_natDegree (K := E) h0,
    resultant_eq_prod_eval _ _ _ hdeg (IsAlgClosed.splits _),
    (geom_monic (K := E) h0).leadingCoeff,one_pow,one_mul]
  have heval : (fun z => eval z ((normalizedPoly p m r).map φ)) =
      normalizedTargetValue p r N := by
    funext z
    simp [normalizedTargetValue,normalizedPoly,φ,N]
  rw [heval]

private theorem ratCast_tower (x : ℚ) :
    (x : E) = ((x : ℚ_[p]) : E) := by
  change Rat.castHom E x = ((algebraMap ℚ_[p] E).comp (Rat.castHom ℚ_[p])) x
  congr 1

private theorem reference_close (m r : ℕ) (hm : 0<m) (hp3 : 3≤p) (hmp : ¬p∣m) (hr : 2≤r)
    (h1 : v P ≤ v (harmonicValue m (1:E)))
    (hshallow : ∀ z : E, z^m=1 → z≠1 → (v P)^2 < v (harmonicValue m z)) :
    let A := (criticalResultant p m r : ℚ_[p])
    let B := (seedHarmonicAtOne m : ℚ_[p])^(p^r-1) * (seedResultant m : ℚ_[p])^(p^r)
    ‖A-B‖ < ‖B‖ := by
  dsimp only
  let A := (criticalResultant p m r : ℚ_[p])
  let B := (seedHarmonicAtOne m : ℚ_[p])^(p^r-1) * (seedResultant m : ℚ_[p])^(p^r)
  have h := criticalProduct_precision m r hm hp3 hmp hr h1 hshallow
  dsimp only at h
  rw [← criticalResultant_cast m r hm hr,← seedResultant_cast m hm,
    ← seedHarmonicAtOne_cast,ratCast_tower (p := p) (criticalResultant p m r),
    ratCast_tower (p := p) (seedResultant m),ratCast_tower (p := p) (seedHarmonicAtOne m)] at h
  simp_rw [← map_pow (algebraMap ℚ_[p] E),← map_mul (algebraMap ℚ_[p] E)] at h
  change v ((A : E)-(B : E)) < v (B : E) at h
  rw [← map_sub (algebraMap ℚ_[p] E)] at h
  have hh := NNReal.coe_lt_coe.mpr h
  rw [PadicAlgCl.valuation_coe,PadicAlgCl.valuation_coe,
    PadicAlgCl.norm_extends,PadicAlgCl.norm_extends] at hh
  exact hh

/-- Actual discriminant square-class transfer with no split-root
hypothesis. Shallow nonidentity evaluations are required in the
algebraic closure, but the representative uses only a rational
degree-m resultant and an explicit rational scale. -/
theorem discriminant_squareClass_shallow (m r : ℕ) (hm : 0<m) (hp3 : 3≤p)
    (hmp : ¬p∣m) (hr : 2≤r) (hn : (m*p^r)%4=1)
    (h1 : v P ≤ v (harmonicValue m (1:E)))
    (hshallow : ∀ z : E, z^m=1 → z≠1 → (v P)^2 < v (harmonicValue m z)) :
    let N := m*p^r
    ∃ y : ℚ_[p], y ≠ 0 ∧
      (((Yamamura.truncatedLog N).discr : ℚ) : ℚ_[p]) =
        y*y*((m : ℚ_[p]) * (p : ℚ_[p])^(-((r*(N-2) : ℕ):ℤ)) *
          (seedResultant m : ℚ_[p])) := by
  dsimp only
  let q := p^r
  let N := m*q
  let H : ℚ_[p] := (seedHarmonicAtOne m : ℚ_[p])
  let U : ℚ_[p] := (seedResultant m : ℚ_[p])
  let A : ℚ_[p] := (m : ℚ_[p]) * (p : ℚ_[p])^(-((r*(N-2) : ℕ):ℤ))
  let R : ℚ_[p] := (criticalResultant p m r : ℚ_[p])
  let Δ : ℚ_[p] := (((Yamamura.truncatedLog N).discr : ℚ) : ℚ_[p])
  let B : ℚ_[p] := H^(q-1)*U^q
  have hclose : ‖R-B‖ < ‖B‖ := reference_close m r hm hp3 hmp hr h1 hshallow
  have hB : B≠0 := by
    intro h
    rw [h,sub_zero,norm_zero] at hclose
    exact (not_lt_of_ge (norm_nonneg R)) hclose
  have hR : R≠0 := by
    intro h
    rw [h,zero_sub,norm_neg] at hclose
    exact (lt_irrefl _) hclose
  obtain ⟨x,hx⟩ := padic_close_quotient_square hp3 R B hclose
  have hxr := (div_eq_iff hB).mp hx
  have hx0 : x≠0 := by intro h; exact hR (by simp [h] at hxr; exact hxr)
  have hΔ : Δ = A*R := by
    have h := congrArg (Rat.castHom ℚ_[p]) (discriminant_eq_reference_mul_of_degree
      r (tower_degree (p := p) m r hm (by omega)) hm hn)
    simpa only [map_mul,map_zpow₀,map_natCast,Rat.coe_castHom] using h
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨k,hq⟩ := hpodd.pow (n := r)
  change q=2*k+1 at hq
  have hq' : q-1=2*k := by omega
  let y := x*H^k*U^k
  have he : Δ=y*y*(A*U) := by
    rw [hΔ,hxr]
    unfold B
    rw [hq',hq,pow_add,pow_mul,pow_mul,pow_one]
    unfold y
    ring
  have hH : H ≠ 0 := by
    intro h
    have hpow : 0<q-1 := by
      have := Nat.pow_le_pow_right (by have := (Fact.out : p.Prime).pos; exact this)
        (by omega : 1≤r)
      change p^1≤q at this
      simp only [pow_one] at this
      omega
    exact hB (by simp [B,h,zero_pow hpow.ne'])
  have hU : U ≠ 0 := by
    intro h
    have hq0 : q≠0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    exact hB (by simp [B,h,zero_pow hq0])
  exact ⟨y,mul_ne_zero (mul_ne_zero hx0 (pow_ne_zero _ hH)) (pow_ne_zero _ hU),he⟩


/-- Scaled seed values may have depth up to h+1, including at
the identity. The scale h can be chosen as floor(log_p m).
This includes deeper scaled seeds when h≥1. -/
theorem discriminant_squareClass_scaled_shallow (m r h : ℕ) (hm : 0<m) (hp3 : 3≤p)
    (hmp : ¬p∣m) (hr : 2≤r) (hn : (m*p^r)%4=1)
    (hseed : ∀ z : E, z^m=1 → (v P)^(h+1) ≤ v (P^h*harmonicValue m z)) :
    let N := m*p^r
    ∃ y : ℚ_[p], y ≠ 0 ∧
      (((Yamamura.truncatedLog N).discr : ℚ) : ℚ_[p]) =
        y*y*((m : ℚ_[p]) * (p : ℚ_[p])^(-((r*(N-2) : ℕ):ℤ)) *
          (seedResultant m : ℚ_[p])) := by
  have hp0 : 0<v P := by
    rw [PadicAlgCl.valuation_p]
    exact one_div_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hle (z : E) (hz : z^m=1) : v P ≤ v (harmonicValue m z) := by
    have hs := hseed z hz
    rw [map_mul,map_pow,pow_succ] at hs
    exact le_of_mul_le_mul_left hs (pow_pos hp0 _)
  refine discriminant_squareClass_shallow m r hm hp3 hmp hr hn (hle 1 (one_pow _)) ?_
  intro z hz _
  rw [pow_two]
  exact (mul_lt_of_lt_one_right hp0 (SplitTowerFibers.vp_lt_one (p := p))).trans_le (hle z hz)

private theorem harmonicValue_integral (m : ℕ) (hm : m<p) (z : E) (hz : v z≤1) :
    v (harmonicValue m z) ≤ 1 := by
  unfold harmonicValue
  apply Valuation.map_sum_le v
  intro j hj
  by_cases h0 : j=0
  · subst j
    simp
  · have hnd : ¬p∣j := by
      intro h
      have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h
      have h2 := mem_range.mp hj
      omega
    rw [map_div₀,map_pow,RamifiedShallowPrecision.nat_unit j hnd,div_one]
    exact pow_le_one₀ zero_le hz

/-- It is enough to certify the rational seed resultant's valuation
is at most 1. No factoring into residue-field orbits is needed. -/
theorem shallow_of_seed_resultant (m : ℕ) (hm : 0<m) (hmp : m<p)
    (hR : v P≤v (seedResultant m : E)) :
    ∀ z : E, z^m=1 → z≠1 → (v P)^2 < v (harmonicValue m z) := by
  intro z hz hne
  let T := (geom E m).roots.toFinset
  let f : E → E := harmonicValue m
  have hmem : z∈T := by
    exact Multiset.mem_toFinset.mpr ((mem_roots (geom_monic hm).ne_zero).mpr
      ((geom_isRoot_iff hm z).mpr ⟨hz,hne⟩))
  rw [seedResultant_cast m hm,geom_product_finset hm,map_prod] at hR
  change v P≤∏ w ∈ T,v (f w) at hR
  rw [← mul_prod_erase T (fun w => v (f w)) hmem] at hR
  have hprod : (∏ w ∈ T.erase z,v (f w))≤1 := by
    apply prod_le_one
    intro w hw
    apply harmonicValue_integral m hmp w
    have hwt : w∈T := mem_of_mem_erase hw
    have hroot := (mem_roots (geom_monic hm).ne_zero).mp (Multiset.mem_toFinset.mp hwt)
    exact (root_v_one hm.ne' ((geom_isRoot_iff hm w).mp hroot).1).le
  have hmain := hR.trans (mul_le_of_le_one_right' hprod)
  have hv0 : 0<v P := by
    rw [PadicAlgCl.valuation_p]
    exact one_div_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  rw [pow_two]
  exact (mul_lt_of_lt_one_right hv0 (SplitTowerFibers.vp_lt_one (p := p))).trans_le hmain

/-- A nonsquare rational seed residue can obstruct an entire square
tower even when none of the primitive roots split over Q_p. -/
theorem nonsquare_even_of_seed (m k : ℕ) (hm : 0<m) (hmp : m<p) (hk : 0<k)
    (hp3 : 3≤p) (hn : (m*p^(2*k))%4=1)
    (h1 : v (seedHarmonicAtOne m : E)=1)
    (hR : v P≤v (seedResultant m : E))
    (hu : ¬ IsSquare ((m : ℚ_[p])*(seedResultant m : ℚ_[p]))) :
    ¬ IsSquare ((Yamamura.truncatedLog (m*p^(2*k))).discr) := by
  let N := m*p^(2*k)
  let U : ℚ_[p] := (m : ℚ_[p])*(seedResultant m : ℚ_[p])
  let Qp : ℚ_[p] := (p : ℕ)
  let Z : ℚ_[p] := Qp^(-((k*(N-2) : ℕ):ℤ))
  let D : ℚ_[p] := (((Yamamura.truncatedLog N).discr : ℚ) : ℚ_[p])
  have hp : Qp≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnd : ¬p∣m := fun h => (Nat.not_le_of_lt hmp) (Nat.le_of_dvd hm h)
  have hs := shallow_of_seed_resultant m hm hmp hR
  rw [seedHarmonicAtOne_cast] at h1
  have h1' : v P ≤ v (harmonicValue m (1:E)) := by rw [h1]; exact SplitTowerFibers.vp_lt_one.le
  obtain ⟨y,hy,he⟩ := discriminant_squareClass_shallow m (2*k) hm hp3 hnd (by omega) hn h1' hs
  have hpow : Qp^(-((2*k*(N-2) : ℕ):ℤ)) = Z*Z := by
    have hh : -((2*k*(N-2) : ℕ):ℤ) = -((k*(N-2) : ℕ):ℤ) + -((k*(N-2) : ℕ):ℤ) := by
      push_cast
      ring
    rw [hh,zpow_add₀ hp]
  change D = y*y*((m:ℚ_[p])*Qp^(-((2*k*(N-2) : ℕ):ℤ))*(seedResultant m : ℚ_[p])) at he
  have hD : D=(y*Z)*(y*Z)*U := by rw [he,hpow]; unfold U; ring
  have hZ : Z≠0 := zpow_ne_zero _ hp
  have hunit : (y*Z)*(y*Z)≠0 := mul_ne_zero (mul_ne_zero hy hZ) (mul_ne_zero hy hZ)
  intro hsq
  have hlocal : IsSquare D := hsq.map (Rat.castHom ℚ_[p])
  apply hu
  have h := hlocal.div (IsSquare.mul_self (y*Z))
  simpa only [hD,mul_div_cancel_left₀ _ hunit] using h


private theorem odd_prime_square_power_mod_four (hp3 : 3≤p) (k : ℕ) :
    p^(2*k)%4=1 := by
  have ho : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hm : p%4=1 ∨ p%4=3 := by
    obtain ⟨j,hj⟩ := ho
    omega
  have hs : p^2%4=1 := by
    rw [Nat.pow_mod]
    rcases hm with hh|hh <;> norm_num [hh]
  rw [pow_mul,Nat.pow_mod,hs]
  simp

/-- The only prime dividing an odd prime-power square degree is
never a local witness in that degree. In particular this applies
to every odd prime square, including the hard dyadic quarter. -/
theorem prime_power_even_padic_square (hp3 : 3≤p) (k : ℕ) (hk : 0<k) :
    IsSquare (((Yamamura.truncatedLog (p^(2*k))).discr : ℚ) : ℚ_[p]) := by
  let N := p^(2*k)
  let Z : ℚ_[p] := (p : ℚ_[p])^(-((k*(N-2):ℕ):ℤ))
  have hp : (p : ℚ_[p])≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hH : harmonicValue 1 (1:E)=1 := by
    simp [harmonicValue,Finset.sum_range_succ]
  have h1 : v P ≤ v (harmonicValue 1 (1:E)) := by
    rw [hH,map_one]
    exact SplitTowerFibers.vp_lt_one.le
  have hR : seedResultant 1 = 1 := by
    simp [seedResultant,geom]
  have hnd : ¬p∣1 := (Fact.out : p.Prime).not_dvd_one
  have hh : (1*p^(2*k))%4=1 := by simpa only [one_mul] using odd_prime_square_power_mod_four (p := p) hp3 k
  obtain ⟨y,_,he⟩ := discriminant_squareClass_shallow 1 (2*k) (by decide) hp3 hnd
    (by omega) hh h1 (fun z hz hn => False.elim (hn (by simpa using hz)))
  simp only [one_mul,Nat.cast_one,hR,Rat.cast_one,mul_one] at he
  have hpow : (p : ℚ_[p])^(-((2*k*(N-2):ℕ):ℤ)) = Z*Z := by
    have hh' : -((2*k*(N-2):ℕ):ℤ) = -((k*(N-2):ℕ):ℤ) + -((k*(N-2):ℕ):ℤ) := by
      push_cast
      ring
    rw [hh',zpow_add₀ hp]
  refine ⟨y*Z,?_⟩
  change (((Yamamura.truncatedLog N).discr : ℚ) : ℚ_[p]) = _
  change (((Yamamura.truncatedLog N).discr : ℚ) : ℚ_[p]) =
    y*y*(p : ℚ_[p])^(-((2*k*(N-2):ℕ):ℤ)) at he
  rw [he,hpow]
  ring

end Yamamura.Research.RamifiedShallowSquareClass
