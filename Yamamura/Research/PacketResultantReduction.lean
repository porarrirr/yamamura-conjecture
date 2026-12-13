module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Yamamura.Research.PacketSupportCertificate

public section

namespace Yamamura.Research.PacketResultantReduction

open Polynomial
open scoped BigOperators Polynomial

/-- A monic resultant reduces to the product of the evaluations at the
simple reduced roots, even when the second polynomial loses degree. -/
theorem map_resultant_monic_split {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    (φ : R →+* K) (P A : R[X]) (hP : P.Monic) (s : Finset K)
    (hs : (P.map φ).Splits) (hr : (P.map φ).roots = s.val) :
    φ (P.resultant A P.natDegree A.natDegree) =
      ∏ z ∈ s, (A.map φ).eval z := by
  rw [← Polynomial.resultant_map_map, ← hP.natDegree_map φ,
    Polynomial.resultant_eq_prod_eval _ _ _ Polynomial.natDegree_map_le hs]
  rw [(hP.map φ).leadingCoeff, one_pow, one_mul, hr]
  rfl

/-- The degree-one coefficient of the product of affine factors is exactly
the weighted omission sum; no division by any values is required. -/
theorem coefficient_one_linear_product {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (w j : ι → R) :
    (∏ i ∈ s, (C (w i) + X * C (j i))).coeff 1 =
      ∑ i ∈ s, j i * ∏ a ∈ s.erase i, w a := by
  have hmul (F G : R[X]) :
      (F * G).coeff 1 = F.coeff 0 * G.coeff 1 + F.coeff 1 * G.coeff 0 := by
    exact Polynomial.mul_coeff_one F G
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one, one_ne_zero, ite_false]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, hmul, ih, Finset.sum_insert ha, Finset.erase_insert ha]
      have hsum :
          (∑ k ∈ s, j k * ∏ l ∈ (insert a s).erase k, w l) =
            w a * (∑ k ∈ s, j k * ∏ l ∈ s.erase k, w l) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hak : a ≠ k := by rintro rfl; exact ha hk
        rw [Finset.erase_insert_of_ne hak, Finset.prod_insert (fun h => ha (Finset.mem_erase.mp h).2)]
        ac_rfl
      rw [hsum, Polynomial.coeff_zero_prod]
      simp [Polynomial.coeff_C, add_comm]

/-- The perturbation parameter lives in the coefficient ring of the
stationary polynomial variable. -/
noncomputable def affineFamily {R : Type*} [CommRing R] (A B : R[X]) : Polynomial (R[X]) :=
  A.map C + C (X : R[X]) * B.map C

/-- Split resultant of the affine family is the product of its affine factors. -/
theorem resultant_affine_product {R : Type*} [CommRing R] [Nontrivial R]
    (s : Finset R) (A B : R[X]) (n : ℕ) (hn : (affineFamily A B).natDegree ≤ n) :
    (∏ r ∈ s, ((X - C (C r)) : Polynomial (R[X]))).resultant
      (affineFamily A B)
      (∏ r ∈ s, ((X - C (C r)) : Polynomial (R[X]))).natDegree
      n =
    ∏ r ∈ s, (C (A.eval r) + X * C (B.eval r)) := by
  classical
  rw [Polynomial.resultant_prod_left _ _ _ _ (by simp) hn]
  apply Finset.prod_congr rfl
  intro r hr
  rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hn]
  simp [affineFamily]

/-- The first jet of the split resultant has exactly the product-rule value. -/
theorem resultant_affine_first_jet {R : Type*} [CommRing R] [Nontrivial R]
    [DecidableEq R] (s : Finset R) (A B : R[X]) (n : ℕ) (hn : (affineFamily A B).natDegree ≤ n) :
    ((∏ r ∈ s, ((X - C (C r)) : Polynomial (R[X]))).resultant
      (affineFamily A B)
      (∏ r ∈ s, ((X - C (C r)) : Polynomial (R[X]))).natDegree
      n).coeff 1 =
    ∑ r ∈ s, B.eval r * ∏ t ∈ s.erase r, A.eval t := by
  rw [resultant_affine_product _ _ _ _ hn, coefficient_one_linear_product]

/-- Coefficient reduction commutes with lifting to a constant parameter. -/
theorem map_constant_lift {R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (A : R[X]) :
    (A.map (C : R →+* R[X])).map (Polynomial.mapRingHom φ) =
      (A.map φ).map (C : K →+* K[X]) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext r
  simp

/-- Coefficient reduction commutes with the affine perturbation. -/
theorem map_affineFamily {R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (A B : R[X]) :
    (affineFamily A B).map (Polynomial.mapRingHom φ) =
      affineFamily (A.map φ) (B.map φ) := by
  simp only [affineFamily, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.coe_mapRingHom, Polynomial.map_X, map_constant_lift]

/-- The first coefficient of the original resultant reduces to the residue
field product-rule sum, with the original second-polynomial degree bound. -/
theorem map_resultant_first_jet {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    [DecidableEq K] (φ : R →+* K) (s : Finset K) (P A B : R[X]) (hm : P.Monic)
    (hr : P.map φ = ∏ r ∈ s, (X - C r)) :
    φ (((P.map (C : R →+* R[X])).resultant (affineFamily A B) P.natDegree
      (affineFamily A B).natDegree).coeff 1) =
      ∑ r ∈ s, (B.map φ).eval r * ∏ t ∈ s.erase r, (A.map φ).eval t := by
  have h := Polynomial.natDegree_map_le (p := affineFamily A B)
    (f := Polynomial.mapRingHom φ)
  rw [map_affineFamily] at h
  have hd : ((P.map (C : R →+* R[X])).map (Polynomial.mapRingHom φ)).natDegree =
      P.natDegree := by
    rw [map_constant_lift, (hm.map φ).natDegree_map, hm.natDegree_map]
  have hl :
      ((P.map (C : R →+* R[X])).map (Polynomial.mapRingHom φ)) =
        ∏ r ∈ s, (X - C (C r)) := by
    rw [map_constant_lift, hr]
    change Polynomial.mapRingHom (C : K →+* K[X]) _ = _
    simp only [map_prod, Polynomial.coe_mapRingHom, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
  rw [← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom,
    ← Polynomial.resultant_map_map, ← hd, hl, map_affineFamily]
  exact resultant_affine_first_jet s _ _ _ h

/-- Over an algebraically closed field with nonzero cast of the conductor,
the reduced cyclotomic packet is the product of the distinct primitive roots. -/
theorem cyclotomic_split_packet (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq K]
    (d : ℕ) [NeZero (d : K)] :
    (cyclotomic d ℤ).map (Int.castRingHom K) =
      ∏ r ∈ primitiveRoots d K, (X - C r) := by
  rw [map_cyclotomic_int]
  have h := (IsAlgClosed.splits (cyclotomic d K)).eq_prod_roots_of_monic (cyclotomic.monic d K)
  rw [cyclotomic.roots_eq_primitiveRoots_val] at h
  exact h

/-- Reduction of the actual cyclotomic norm as a value product over primitive roots. -/
theorem cyclotomic_norm_residue (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq K]
    (d : ℕ) [NeZero (d : K)] (A : ℤ[X]) :
    (Int.castRingHom K) ((cyclotomic d ℤ).resultant A (cyclotomic d ℤ).natDegree A.natDegree) =
      ∏ r ∈ primitiveRoots d K, (A.map (Int.castRingHom K)).eval r := by
  apply map_resultant_monic_split (Int.castRingHom K) _ _ (cyclotomic.monic d ℤ)
  · rw [map_cyclotomic_int]
    exact IsAlgClosed.splits _
  · rw [map_cyclotomic_int, cyclotomic.roots_eq_primitiveRoots_val]

/-- Reduction of the exact cyclotomic first jet as the weighted omission sum. -/
theorem cyclotomic_jet_residue (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq K]
    (d : ℕ) [NeZero (d : K)] (A B : ℤ[X]) :
    (Int.castRingHom K)
      ((((cyclotomic d ℤ).map (C : ℤ →+* ℤ[X])).resultant (affineFamily A B)
        (cyclotomic d ℤ).natDegree (affineFamily A B).natDegree).coeff 1) =
    ∑ r ∈ primitiveRoots d K, (B.map (Int.castRingHom K)).eval r *
      ∏ t ∈ (primitiveRoots d K).erase r, (A.map (Int.castRingHom K)).eval t := by
  exact map_resultant_first_jet (Int.castRingHom K) _ _ _ _
    (cyclotomic.monic d ℤ) (cyclotomic_split_packet K d)

/-- Distinct positive conductors give disjoint primitive-root packets. -/
theorem primitive_packets_disjoint {K : Type*} [Field K] [DecidableEq K]
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hne : d ≠ e) :
    Disjoint (primitiveRoots d K) (primitiveRoots e K) := by
  apply Finset.disjoint_left.mpr
  intro r hr hd'
  exact hne (((mem_primitiveRoots hd).mp hr).eq_orderOf.trans
    (((mem_primitiveRoots he).mp hd').eq_orderOf.symm))

/-- Removing a factor prime to the residue characteristic does not change the zero test. -/
theorem strip_norm_zero_iff {K : Type*} [CommRing K] [IsDomain K] (p M D : ℕ)
    [CharP K p] (hD : ¬ p ∣ D) :
    ((M * D : ℕ) : K) = 0 ↔ (M : K) = 0 := by
  have hD' : (D : K) ≠ 0 := fun z => hD ((CharP.cast_eq_zero_iff K p D).mp z)
  rw [Nat.cast_mul, mul_eq_zero]
  exact or_iff_left hD'

/-- Taking the magnitude of the signed jet does not change its residue zero test. -/
theorem signed_jet_zero_iff {K : Type*} [Ring K] (z : ℤ) :
    (z.natAbs : K) = 0 ↔ (z : K) = 0 := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
      simp only [Int.natAbs_negSucc, Nat.cast_succ, Int.cast_negSucc]
      rw [neg_eq_zero]

/-- Stationary packet norm over the integers. -/
noncomputable def integerPacketNorm (d : ℕ) (A : ℤ[X]) : ℤ :=
  (cyclotomic d ℤ).resultant A (cyclotomic d ℤ).natDegree A.natDegree

/-- First jet in direction one of the integer stationary packet. -/
noncomputable def integerPacketJet (d : ℕ) (A : ℤ[X]) : ℤ :=
  (((cyclotomic d ℤ).map (C : ℤ →+* ℤ[X])).resultant (affineFamily A 1)
    (cyclotomic d ℤ).natDegree (affineFamily A 1).natDegree).coeff 1

/-- Exact zero test for the normalized magnitude of the integer norm. -/
theorem stripped_cyclotomic_norm_residue_zero {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] (p d M D : ℕ) [CharP K p] [NeZero (d : K)]
    (A : ℤ[X]) (hW : ((M * D : ℕ) : ℤ) = integerPacketNorm d A)
    (hD : ¬ p ∣ D) :
    (M : K) = 0 ↔ ∏ r ∈ primitiveRoots d K, (A.map (Int.castRingHom K)).eval r = 0 := by
  rw [← strip_norm_zero_iff p M D hD, ← Int.cast_natCast, hW, integerPacketNorm]
  rw [show ((cyclotomic d ℤ).resultant A (cyclotomic d ℤ).natDegree A.natDegree : K) =
    ∏ r ∈ primitiveRoots d K, (A.map (Int.castRingHom K)).eval r from
    cyclotomic_norm_residue K d A]

/-- The generic support induction applies to the actual integer resultants
and jets after stripping any factor prime to the characteristic. -/
theorem certified_cyclotomic_union_at_prime {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] (p d M J P D : ℕ) [CharP K p] [NeZero (d : K)]
    (hp : p.Prime) (A : ℤ[X]) (old : Finset K)
    (hW : ((M * D : ℕ) : ℤ) = integerPacketNorm d A)
    (hJ : J = (integerPacketJet d A).natAbs) (hD : ¬ p ∣ D)
    (hP : (P : K) = 0 ↔ ∏ r ∈ old, (A.map (Int.castRingHom K)).eval r = 0)
    (hc : ¬ p ∣ M.gcd ((J % M * (P % M)) % M))
    (hold : PacketSupportCertificate.AtMostOneContact old
      (fun r => (A.map (Int.castRingHom K)).eval r)) :
    PacketSupportCertificate.AtMostOneContact (old ∪ primitiveRoots d K)
      (fun r => (A.map (Int.castRingHom K)).eval r) := by
  apply PacketSupportCertificate.certified_union_step_at_prime p M J P hp old (primitiveRoots d K)
    (fun r => (A.map (Int.castRingHom K)).eval r) (fun _ => 1) _ _ hP _ hc hold
  · exact stripped_cyclotomic_norm_residue_zero p d M D A hW hD
  · rw [hJ, signed_jet_zero_iff, integerPacketJet]
    rw [show (((((cyclotomic d ℤ).map (C : ℤ →+* ℤ[X])).resultant (affineFamily A 1)
        (cyclotomic d ℤ).natDegree (affineFamily A 1).natDegree).coeff 1 : ℤ) : K) =
        ∑ r ∈ primitiveRoots d K, ((1 : ℤ[X]).map (Int.castRingHom K)).eval r *
          ∏ t ∈ (primitiveRoots d K).erase r, (A.map (Int.castRingHom K)).eval t from
      cyclotomic_jet_residue K d A 1]
    simp
  · exact fun _ _ => one_ne_zero

/-- The earlier conductor union is disjoint from a new positive conductor. -/
theorem previous_conductors_disjoint {K : Type*} [Field K] [DecidableEq K]
    (ds : Finset ℕ) {d : ℕ} (hd : 0 < d) (h : d ∉ ds)
    (hs : ∀ e ∈ ds, 0 < e) :
    Disjoint (ds.biUnion fun e => primitiveRoots e K) (primitiveRoots d K) := by
  apply Finset.disjoint_left.mpr
  intro x hx hxd
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  have hne : e ≠ d := fun eq => h (eq ▸ he)
  exact Finset.disjoint_left.mp (primitive_packets_disjoint (hs e he) hd hne) hxe hxd

/-- An incremental integer packet check preserves both invariants: geometric
contact uniqueness and the residue zero-test for the accumulated product. -/
theorem certified_cyclotomic_state_step {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] (p d M J P D : ℕ) [CharP K p] [NeZero (d : K)]
    (hp : p.Prime) (A : ℤ[X]) (old : Finset K)
    (hW : ((M * D : ℕ) : ℤ) = integerPacketNorm d A)
    (hJ : J = (integerPacketJet d A).natAbs) (hD : ¬ p ∣ D)
    (hP : (P : K) = 0 ↔ ∏ r ∈ old, (A.map (Int.castRingHom K)).eval r = 0)
    (hc : ¬ p ∣ M.gcd ((J % M * (P % M)) % M))
    (hdis : Disjoint old (primitiveRoots d K))
    (hold : PacketSupportCertificate.AtMostOneContact old
      (fun r => (A.map (Int.castRingHom K)).eval r)) :
    PacketSupportCertificate.AtMostOneContact (old ∪ primitiveRoots d K)
        (fun r => (A.map (Int.castRingHom K)).eval r) ∧
      (((P * M : ℕ) : K) = 0 ↔
        ∏ r ∈ old ∪ primitiveRoots d K, (A.map (Int.castRingHom K)).eval r = 0) := by
  exact ⟨certified_cyclotomic_union_at_prime p d M J P D hp A old hW hJ hD hP hc hold,
    PacketSupportCertificate.product_zero_state old (primitiveRoots d K)
      (fun r => (A.map (Int.castRingHom K)).eval r) P M hdis hP
      (stripped_cyclotomic_norm_residue_zero p d M D A hW hD)⟩

end Yamamura.Research.PacketResultantReduction
