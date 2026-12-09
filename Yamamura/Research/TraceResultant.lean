module

public import Yamamura.Research.TraceNorm
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Reciprocal root fibers and compressed cyclotomic resultants. -/

@[expose] public section

namespace Yamamura

open Polynomial
open scoped BigOperators

/-- A stable finite set of nonidentity odd roots of unity has trace fibers of size two. -/
theorem trace_fiber {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (s : Finset K) (hs : ∀ z ∈ s, z ≠ 0 ∧ z ≠ 1 ∧ z ^ (2*m+1) = 1)
    (hinv : ∀ z ∈ s, z⁻¹ ∈ s) {z : K} (hz : z ∈ s) :
    s.filter (fun w => w+w⁻¹ = z+z⁻¹) = {z, z⁻¹} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, h⟩
    exact eq_or_eq_inv_of_same_trace (hs z hz).1 (hs w hw).1 h.symm
  · rintro (rfl|rfl)
    · exact ⟨hz, rfl⟩
    · exact ⟨hinv _ hz, by rw [inv_inv, add_comm]⟩

theorem card_eq_two_mul_card_traces {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (s : Finset K) (hs : ∀ z ∈ s, z ≠ 0 ∧ z ≠ 1 ∧ z ^ (2*m+1) = 1)
    (hinv : ∀ z ∈ s, z⁻¹ ∈ s) :
    s.card = 2 * (s.image (fun z => z+z⁻¹)).card := by
  rw [Finset.card_eq_sum_card_image (fun z : K => z+z⁻¹) s]
  have htwo (t : K) (ht : t ∈ s.image (fun z => z+z⁻¹)) :
      (s.filter (fun z => z+z⁻¹ = t)).card = 2 := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    have ⟨h0,h1,hp⟩ := hs z hz
    rw [trace_fiber s hs hinv hz, Finset.card_insert_of_notMem]
    · simp
    · simpa only [Finset.mem_singleton] using ne_inv_of_odd_root h0 h1 hp
  have hh : (∑ t ∈ s.image (fun z => z+z⁻¹), (s.filter (fun z => z+z⁻¹ = t)).card) =
      ∑ _ ∈ s.image (fun z => z+z⁻¹), 2 := Finset.sum_congr rfl htwo
  -- Reexpress the left hand side without rewriting the cardinal in the right hand side.
  simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm] using hh

theorem prod_eval₂_eq_prod_traceNorm {R K : Type*} [CommRing R] [Field K] [DecidableEq K] {m : ℕ}
    (f : R →+* K)
    (s : Finset K) (hs : ∀ z ∈ s, z ≠ 0 ∧ z ≠ 1 ∧ z ^ (2*m+1) = 1)
    (hinv : ∀ z ∈ s, z⁻¹ ∈ s) (A : R[X]) :
    (∏ z ∈ s, A.eval₂ f z) =
      ∏ t ∈ s.image (fun z => z+z⁻¹), (compressedTraceNorm m A).eval₂ f t := by
  rw [← Finset.prod_fiberwise_of_maps_to
    (fun z hz => Finset.mem_image_of_mem (fun z : K => z+z⁻¹) hz)]
  apply Finset.prod_congr rfl
  intro t ht
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
  have ⟨h0,h1,hp⟩ := hs z hz
  rw [trace_fiber s hs hinv hz, Finset.prod_insert, Finset.prod_singleton,
    compressedTraceNorm_root_eval₂ f A h0 h1 hp]
  simpa only [Finset.mem_singleton] using ne_inv_of_odd_root h0 h1 hp

/-- The odd geometric polynomial. -/
noncomputable def oddGeom (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (2*m+1), X ^ j

private theorem geom_monic_natDegree (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (X : R[X]) ^ j).Monic ∧
      (∑ j ∈ Finset.range (n+1), (X : R[X]) ^ j).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p : R[X] := ∑ j ∈ Finset.range (n+1), X ^ j
    have hp : p.natDegree < ((X : R[X]) ^ (n+1)).natDegree := by
      rw [natDegree_X_pow, ih.2]
      omega
    rw [Finset.sum_range_succ]
    exact ⟨(monic_X_pow _).add_of_right (degree_lt_degree hp),
      (natDegree_add_eq_right_of_natDegree_lt hp).trans (natDegree_X_pow _)⟩

theorem oddGeom_monic_natDegree (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    (oddGeom R m).Monic ∧ (oddGeom R m).natDegree = 2*m :=
  geom_monic_natDegree R (2*m)

/-- Exact equality of the large geometric resultant and its half-degree trace version. -/
theorem oddGeom_resultant_eq_trace_of_embedding {R K : Type*} [CommRing R] [Nontrivial R]
    [Field K] [CharZero K] [IsAlgClosed K] (f : R →+* K) (hf : Function.Injective f)
    (m : ℕ) (A : R[X]) :
    resultant (oddGeom R m) A =
      resultant ((traceSum m).map (Int.castRingHom R)) (compressedTraceNorm m A) := by
  classical
  let G := (oddGeom R m).map f
  let Q₀ := (traceSum m).map (Int.castRingHom R)
  let Q := Q₀.map f
  let B := (compressedTraceNorm m A).map f
  have hGmon : G.Monic := (oddGeom_monic_natDegree R m).1.map f
  have hQ₀mon : Q₀.Monic := (traceSum_monic_natDegree m).1.map _
  have hQmon : Q.Monic := hQ₀mon.map f
  have hGdeg : G.natDegree = 2*m :=
    (natDegree_map_eq_of_injective hf (oddGeom R m)).trans (oddGeom_monic_natDegree R m).2
  have hQdeg : Q.natDegree = m := by
    rw [show Q = Q₀.map f by rfl, natDegree_map_eq_of_injective hf]
    exact ((traceSum_monic_natDegree m).1.natDegree_map _).trans (traceSum_monic_natDegree m).2
  have hGsplit : G.Splits := IsAlgClosed.splits _
  have hQsplit : Q.Splits := IsAlgClosed.splits _
  have hc : ((2*m+1 : ℕ) : K) ≠ 0 := by exact_mod_cast (show 2*m+1 ≠ 0 by omega)
  have hGform : G = ∑ j ∈ Finset.range (2*m+1), (X : K[X]) ^ j := by
    simp [G, oddGeom, Polynomial.map_sum]
  have hGsep : G.Separable := by
    have hprod : G * (X-1) = X ^ (2*m+1) - 1 := by
      rw [hGform, geom_sum_mul]
    have hsep : (X ^ (2*m+1) - 1 : K[X]).Separable := by
      simpa only [map_one] using separable_X_pow_sub_C (1 : K) hc one_ne_zero
    exact hsep.of_dvd ⟨X-1, hprod.symm⟩
  have heval (z : K) : G.eval z = ∑ j ∈ Finset.range (2*m+1), z ^ j := by
    simp [hGform]
  let s := G.roots.toFinset
  have hsval : s.val = G.roots := (Multiset.toFinset_val _).trans
    (Multiset.dedup_eq_self.mpr (nodup_roots hGsep))
  have hsCard : s.card = 2*m :=
    (congrArg Multiset.card hsval).trans (hGsplit.natDegree_eq_card_roots.symm.trans hGdeg)
  have hs (z : K) (hz : z ∈ s) : z ≠ 0 ∧ z ≠ 1 ∧ z ^ (2*m+1) = 1 := by
    have hzr : z ∈ G.roots := by simpa [s] using hz
    have hz0 : (∑ j ∈ Finset.range (2*m+1), z ^ j) = 0 := by
      rw [← heval]
      exact (mem_roots hGmon.ne_zero).mp hzr
    have hz1 : z ^ (2*m+1) = 1 := by
      have hmul := geom_sum_mul z (2*m+1)
      rw [hz0, zero_mul] at hmul
      exact sub_eq_zero.mp hmul.symm
    refine ⟨?_, ?_, hz1⟩
    · intro h
      simp [h] at hz1
    · intro h
      subst z
      exact hc (by simpa using hz0)
  have hi (z : K) (hz : z ∈ s) : z⁻¹ ∈ s := by
    have ⟨_,h1,hp⟩ := hs z hz
    have hpi : (z⁻¹)^(2*m+1) = 1 := by rw [inv_pow, hp, inv_one]
    have h1i : z⁻¹ ≠ 1 := by simpa using h1
    have hsum := geom_sum_mul (z⁻¹) (2*m+1)
    rw [hpi, sub_self] at hsum
    have he : G.eval (z⁻¹) = 0 := by
      rw [heval]
      exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr h1i)
    exact Multiset.mem_toFinset.mpr ((mem_roots hGmon.ne_zero).mpr he)
  let t := s.image (fun z => z+z⁻¹)
  have htCard : t.card = m := by
    have h := card_eq_two_mul_card_traces s hs hi
    change s.card = 2*t.card at h
    omega
  have htval : t.val = Q.roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply Finset.val_le_iff_val_subset.mpr
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (show y ∈ t from hy)
      have ⟨_,h1,hp⟩ := hs z hz
      apply (mem_roots hQmon.ne_zero).mpr
      have hfint : f.comp (Int.castRingHom R) = Int.castRingHom K := Subsingleton.elim _ _
      rw [IsRoot.def, show Q = ((traceSum m).map (Int.castRingHom R)).map f by rfl,
        eval_map, eval₂_map, hfint]
      exact traceSum_root h1 hp
    · change Q.roots.card ≤ t.card
      rw [htCard, ← hQdeg]
      exact card_roots' _
  apply hf
  rw [← resultant_map_map, ← resultant_map_map]
  have hL : resultant G (A.map f) = ∏ z ∈ s, A.eval₂ f z := by
    rw [resultant_eq_prod_eval _ _ _ le_rfl hGsplit, hGmon.leadingCoeff, one_pow, one_mul, ← hsval]
    simp only [eval_map, Finset.prod_eq_multiset_prod]
  have hR : resultant Q B =
      ∏ t' ∈ t, (compressedTraceNorm m A).eval₂ f t' := by
    rw [resultant_eq_prod_eval _ _ _ le_rfl hQsplit, hQmon.leadingCoeff, one_pow, one_mul, ← htval]
    simp only [B, eval_map, Finset.prod_eq_multiset_prod]
  simpa only [G,Q,Q₀,B,natDegree_map_eq_of_injective hf] using
    hL.trans ((prod_eval₂_eq_prod_traceNorm f s hs hi A).trans hR.symm)

/-- Rational version, without clearing denominators in the polynomial being evaluated. -/
theorem oddGeom_resultant_eq_trace_rat (m : ℕ) (A : ℚ[X]) :
    resultant (oddGeom ℚ m) A =
      resultant ((traceSum m).map (Int.castRingHom ℚ)) (compressedTraceNorm m A) :=
  oddGeom_resultant_eq_trace_of_embedding (algebraMap ℚ (AlgebraicClosure ℚ))
    (algebraMap ℚ (AlgebraicClosure ℚ)).injective m A

/-- Integral version, suitable for modular reduction of both resultants. -/
theorem oddGeom_resultant_eq_trace_int (m : ℕ) (A : ℤ[X]) :
    resultant (oddGeom ℤ m) A =
      resultant ((traceSum m).map (Int.castRingHom ℤ)) (compressedTraceNorm m A) :=
  oddGeom_resultant_eq_trace_of_embedding (Int.castRingHom (AlgebraicClosure ℚ))
    Int.cast_injective m A

/-- For an odd-degree polynomial with geometric derivative, the signed discriminant
times the leading coefficient equals the compressed resultant. -/
theorem discr_mul_leadingCoeff_eq_trace (m : ℕ) (A : ℚ[X])
    (hdeg : A.natDegree = 2*m+1) (hder : A.derivative = oddGeom ℚ m) :
    (-1 : ℚ) ^ (A.natDegree * (A.natDegree - 1) / 2) * A.leadingCoeff * A.discr =
      resultant ((traceSum m).map (Int.castRingHom ℚ)) (compressedTraceNorm m A) := by
  have hpos : 0 < A.degree := natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega)
  have hd : (oddGeom ℚ m).natDegree = A.natDegree - 1 := by
    rw [(oddGeom_monic_natDegree ℚ m).2, hdeg]
    omega
  have hflip : resultant A (oddGeom ℚ m) = resultant (oddGeom ℚ m) A := by
    rw [resultant_comm A (oddGeom ℚ m), hdeg, (oddGeom_monic_natDegree ℚ m).2,
      show (2*m+1)*(2*m) = 2*((2*m+1)*m) by ring, pow_mul]
    simp
  rw [← resultant_deriv hpos, hder, ← hd, hflip, oddGeom_resultant_eq_trace_rat]

end Yamamura
