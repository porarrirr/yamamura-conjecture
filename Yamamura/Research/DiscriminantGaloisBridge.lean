module

public import Yamamura.Target
import all Yamamura.Target
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! # Discriminant witnesses and the Galois permutation action -/

public noncomputable section
namespace Yamamura.Research.DiscriminantGaloisBridge

open Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem map_det_vandermonde {n : ℕ} (r : Fin n → E)
    (g : E ≃ₐ[K] E) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, g (r i) = r (π i)) :
    g (Matrix.vandermonde r).det =
      (Equiv.Perm.sign π : E) * (Matrix.vandermonde r).det := by
  rw [AlgEquiv.map_det]
  have he : g.mapMatrix (Matrix.vandermonde r) = (Matrix.vandermonde r).submatrix π id := by
    ext i j
    change g (r i ^ (j : ℕ)) = r (π i) ^ (j : ℕ)
    rw [map_pow, hπ]
  rw [he, Matrix.det_permute]

/-- The fixed-element half of the discriminant criterion. The displayed square
identity is the only required connection to a polynomial discriminant. -/
theorem isSquare_of_even_root_permutations [IsGalois K E] [FiniteDimensional K E]
    {n : ℕ} (r : Fin n → E) (c d : K)
    (hsq : (algebraMap K E c * (Matrix.vandermonde r).det)^2 = algebraMap K E d)
    (hEven : ∀ g : E ≃ₐ[K] E, ∃ π : Equiv.Perm (Fin n),
      Equiv.Perm.sign π = 1 ∧ ∀ i, g (r i) = r (π i)) :
    IsSquare d := by
  let w := algebraMap K E c * (Matrix.vandermonde r).det
  have hw : ∀ g : E ≃ₐ[K] E, g w = w := by
    intro g
    obtain ⟨π, hsign, hπ⟩ := hEven g
    simp [w, map_det_vandermonde r g π hπ, hsign]
  obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed w).mpr hw
  refine ⟨x, (algebraMap K E).injective ?_⟩
  rw [map_mul, hx, ← pow_two]
  exact hsq.symm

open Finset in
private theorem prod_root_differences {n : ℕ} (r : Fin n → E) :
    (∏ i : Fin n, ∏ j ∈ univ.erase i, (r i - r j)) =
      (-1 : E)^(n * (n - 1) / 2) * (Matrix.vandermonde r).det^2 := by
  classical
  have split (i : Fin n) : univ.erase i = Iio i ∪ Ioi i := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  have disj (i : Fin n) : Disjoint (Iio i) (Ioi i) := by
    exact disjoint_left.mpr fun j hj hk => (lt_asymm (mem_Iio.mp hj) (mem_Ioi.mp hk))
  have hswap (f : Fin n → Fin n → E) :
      (∏ i : Fin n, ∏ j ∈ Ioi i, f i j) = ∏ i : Fin n, ∏ j ∈ Iio i, f j i :=
    prod_comm' (by simp)
  have hsign : (∏ i : Fin n, ∏ j ∈ Ioi i, (r i - r j)) =
      (-1 : E)^(n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Iio i, (r i - r j)) := by
    rw [hswap]
    calc
      _ = ∏ i : Fin n, ∏ j ∈ Iio i, (-1 : E) * (r i - r j) := by
        congr 1
        funext i
        exact prod_congr rfl fun j _ => by ring
      _ = _ := by
        simp only [prod_mul_distrib, prod_const, Finset.prod_pow_eq_pow_sum, Fin.card_Iio]
        have h : (∑ i : Fin n, i.val) = n * (n - 1) / 2 := by
          rw [Fin.sum_univ_eq_sum_range (f := fun i => i), Finset.sum_range_id]
        rw [h]
  simp_rw [split, prod_union (disj _), prod_mul_distrib]
  rw [hsign, Matrix.det_vandermonde, hswap]
  ring

open Finset in
private theorem eval_derivative_indexed {n : ℕ} (r : Fin n → E) (c : E) (i : Fin n) :
    (C c * ∏ j : Fin n, (X - C (r j))).derivative.eval (r i) =
      c * ∏ j ∈ univ.erase i, (r i - r j) := by
  classical
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_prod_finset, eval_mul,
    eval_C, eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro j _ hji
    have hi : i ∈ (univ : Finset (Fin n)).erase j := by simp [Ne.symm hji]
    simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_eq_zero hi (sub_self _), zero_mul]
  · simp

open Finset in
private theorem prod_over_roots {M : Type*} [CommMonoid M] {f : K[X]}
    (hf : f.Separable) (e : Fin f.natDegree ≃ f.rootSet E) (g : E → M) :
    (((f.map (algebraMap K E)).roots).map g).prod = ∏ i, g (e i : E) := by
  classical
  let F := f.map (algebraMap K E)
  change (F.roots.map g).prod = _
  rw [Finset.prod_multiset_map_count]
  have hcount : ∀ x ∈ F.roots.toFinset, F.roots.count x = 1 := by
    intro x hx
    exact Multiset.count_eq_one_of_mem (nodup_roots (hf.map (f := algebraMap K E))) (Multiset.mem_toFinset.mp hx)
  calc
    _ = ∏ x ∈ F.roots.toFinset, g x := by
      exact Finset.prod_congr rfl fun x hx => by rw [hcount x hx, pow_one]
    _ = ∏ x : f.rootSet E, g x := by
      rw [Finset.prod_set_coe]
      congr 1
      ext x
      simp [rootSet_def, F, aroots]
    _ = _ := (Fintype.prod_equiv e (fun i => g (e i : E)) (fun x : f.rootSet E => g x) (fun _ => rfl)).symm

set_option maxHeartbeats 1000000 in
open Finset in
private theorem map_discr_eq_square {f : K[X]} (hf : f.Separable)
    (hn : 0 < f.natDegree) (hs : (f.map (algebraMap K E)).Splits)
    (e : Fin f.natDegree ≃ f.rootSet E) :
    algebraMap K E f.discr =
      (algebraMap K E f.leadingCoeff ^ (f.natDegree - 1) *
        (Matrix.vandermonde (fun i => (e i : E))).det)^2 := by
  classical
  let F := f.map (algebraMap K E)
  let r : Fin f.natDegree → E := fun i => (e i : E)
  let c := algebraMap K E f.leadingCoeff
  let m := f.natDegree * (f.natDegree - 1) / 2
  have hdeg : F.natDegree = f.natDegree := natDegree_map_eq_of_injective (algebraMap K E).injective f
  have hlc : F.leadingCoeff = c := leadingCoeff_map_of_injective (algebraMap K E).injective _
  have hc : c ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap K E).injective).2 (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have hF : F = C c * ∏ i, (X - C (r i)) := by
    calc
      F = C F.leadingCoeff * (F.roots.map (fun x => X - C x)).prod := hs.eq_prod_roots
      _ = _ := congrArg₂ (· * ·) (congrArg C hlc) (prod_over_roots hf e (fun x => X - C x))
  have hr := congrArg (algebraMap K E) (resultant_deriv (natDegree_pos_iff_degree_pos.mp hn))
  rw [← resultant_map_map, ← derivative_map] at hr
  simp only [map_mul, map_pow, map_neg, map_one] at hr
  change F.resultant F.derivative f.natDegree (f.natDegree - 1) =
    (-1 : E)^m * c * algebraMap K E f.discr at hr
  have hres := resultant_eq_prod_eval F F.derivative _ F.natDegree_derivative_le hs
  rw [hlc, hdeg, prod_over_roots hf e (fun x => F.derivative.eval x)] at hres
  rw [hres] at hr
  have he (i : Fin f.natDegree) : F.derivative.eval (r i) =
      c * ∏ j ∈ univ.erase i, (r i - r j) := by
    rw [hF, eval_derivative_indexed]
  change c^(f.natDegree - 1) * (∏ i, F.derivative.eval (r i)) =
    (-1 : E)^m * c * algebraMap K E f.discr at hr
  simp only [he, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_root_differences] at hr
  change c^(f.natDegree - 1) *
    (c^f.natDegree * ((-1 : E)^m * (Matrix.vandermonde r).det^2)) =
    (-1 : E)^m * c * algebraMap K E f.discr at hr
  change algebraMap K E f.discr = (c^(f.natDegree - 1) * (Matrix.vandermonde r).det)^2
  have hs0 : (-1 : E)^m * c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simp)) hc
  apply mul_left_cancel₀ hs0
  rw [← hr]
  have hadd : f.natDegree = (f.natDegree - 1) + 1 := by omega
  have hpow : c ^ f.natDegree = c ^ (f.natDegree - 1) * c := by
    conv_lhs => rw [hadd, pow_succ]
  rw [hpow]
  ring

private instance factSplitsSplittingField (f : K[X]) :
    Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩

/-- The natural permutation representation on roots in the chosen splitting field. -/
def rootAction (f : K[X]) : f.Gal →* Equiv.Perm (f.rootSet f.SplittingField) :=
  Polynomial.Gal.galActionHom f f.SplittingField

/-- The alternating subgroup on the roots in the chosen splitting field. -/
def alternatingRoots (f : K[X]) : Subgroup (Equiv.Perm (f.rootSet f.SplittingField)) := by
  classical
  exact alternatingGroup _

/-- A nonsquare discriminant supplies an odd permutation in the Galois action. -/
theorem not_le_alternating_of_not_isSquare_discr {f : K[X]}
    (hf : f.Separable) (hn : 0 < f.natDegree) (hD : ¬ IsSquare f.discr) :
    ¬ (rootAction f).range ≤ alternatingRoots f := by
  classical
  let L := f.SplittingField
  have hs : (f.map (algebraMap K L)).Splits := SplittingField.splits f
  let : IsGalois K L := IsGalois.of_separable_splitting_field hf
  let e : Fin f.natDegree ≃ f.rootSet L := (Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hf hs)).symm
  intro hEven
  apply hD
  refine isSquare_of_even_root_permutations (fun i => (e i : L))
    (f.leadingCoeff ^ (f.natDegree - 1)) f.discr ?_ ?_
  · simpa only [map_pow] using (map_discr_eq_square hf hn hs e).symm
  · intro σ
    let a := Polynomial.Gal.galActionHom f L (Polynomial.Gal.restrict f L σ)
    let π := e.symm.permCongr a
    refine ⟨π, ?_, ?_⟩
    · change Equiv.Perm.sign (e.symm.permCongr a) = 1
      rw [Equiv.Perm.sign_permCongr]
      have ha : a ∈ alternatingRoots f := hEven ⟨_, rfl⟩
      exact Equiv.Perm.mem_alternatingGroup.mp ha
    · intro i
      simpa [π, a] using (Polynomial.Gal.galActionHom_restrict f L σ (e i)).symm

private theorem subgroup_eq_top_of_alternating_and_odd
    {α : Type*} [Fintype α] [DecidableEq α] (H : Subgroup (Equiv.Perm α))
    (hA : alternatingGroup α ≤ H) (hOdd : ¬ H ≤ alternatingGroup α) : H = ⊤ := by
  classical
  obtain ⟨g, hg, hg'⟩ := IsConcreteLE.not_le_iff_exists.mp hOdd
  have sign_odd {x : Equiv.Perm α} (h : x ∉ alternatingGroup α) :
      Equiv.Perm.sign x = -1 := by
    apply Units.ext
    have h1 : (↑(Equiv.Perm.sign x) : ℤ) ≠ 1 := by
      intro hx
      exact h (Equiv.Perm.mem_alternatingGroup.mpr (Units.ext hx))
    exact (Int.isUnit_eq_one_or (Equiv.Perm.sign x).isUnit).resolve_left h1
  apply top_unique
  intro x _
  by_cases hx : x ∈ alternatingGroup α
  · exact hA hx
  · have hax : x * g⁻¹ ∈ alternatingGroup α := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, sign_odd hx, sign_odd hg']
      decide
    simpa using H.mul_mem (hA hax) hg

/-- General consumer for a nonsquare-discriminant witness and alternating
containment. In particular, the equality of degrees and the root enumeration
are not extra hypotheses for the Yamamura application. -/
theorem gal_symm_of_alternating_and_not_isSquare_discr {f : K[X]}
    (hf : f.Separable) (hn : 0 < f.natDegree) (hD : ¬ IsSquare f.discr)
    (hA : alternatingRoots f ≤ (rootAction f).range) :
    Nonempty (f.Gal ≃* Equiv.Perm (Fin f.natDegree)) := by
  classical
  let L := f.SplittingField
  let G := rootAction f
  have htop : G.range = ⊤ := subgroup_eq_top_of_alternating_and_odd _ hA
    (not_le_alternating_of_not_isSquare_discr hf hn hD)
  let equiv := MulEquiv.ofBijective G ⟨Polynomial.Gal.galActionHom_injective f L, MonoidHom.range_eq_top.mp htop⟩
  let e := Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hf (SplittingField.splits f))
  exact ⟨equiv.trans e.permCongrHom⟩

/-- In characteristic zero a nonsquare discriminant already guarantees
separability, because zero is a square. -/
theorem separable_of_not_isSquare_discr [CharZero K] {f : K[X]}
    (hn : 0 < f.natDegree) (hD : ¬ IsSquare f.discr) : f.Separable := by
  have hD0 : f.discr ≠ 0 := fun hz => hD ⟨0, by simp [hz]⟩
  have hr : f.resultant f.derivative ≠ 0 := by
    change f.resultant f.derivative f.natDegree f.derivative.natDegree ≠ 0
    rw [Polynomial.natDegree_derivative, resultant_deriv (natDegree_pos_iff_degree_pos.mp hn)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn))) hD0
  by_contra hs
  exact hr (resultant_eq_zero_iff.mpr ⟨Or.inl (ne_zero_of_natDegree_gt hn), hs⟩)

/-- In characteristic zero a nonzero degree and the two mathematical
obligations suffice: alternating containment and discriminant nonsquareness. -/
theorem gal_symm_of_alternating_and_nonsquare [CharZero K] {f : K[X]}
    (hn : 0 < f.natDegree) (hD : ¬ IsSquare f.discr)
    (hA : alternatingRoots f ≤ (rootAction f).range) :
    Nonempty (f.Gal ≃* Equiv.Perm (Fin f.natDegree)) :=
  gal_symm_of_alternating_and_not_isSquare_discr (separable_of_not_isSquare_discr hn hD) hn hD hA

private theorem truncation_natDegree {n : ℕ} (hn : 0 < n) :
    (Yamamura.truncatedLog n).natDegree = n := by
  unfold Yamamura.truncatedLog
  refine le_antisymm (natDegree_add_le_of_degree_le (by simp) ?_) ?_
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hi))
  · apply le_natDegree_of_ne_zero
    rw [coeff_add, coeff_one, ite_eq_right (by omega), zero_add, finsetSum_coeff,
      Finset.sum_eq_single (n - 1)]
    · have he : n - 1 + 1 = n := by omega
      simp [coeff_C_mul, he, Nat.ne_of_gt hn]
    · intro i _ h
      have he : n ≠ i + 1 := by omega
      simp [coeff_C_mul, coeff_X_pow, he]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim

/-- Pointwise version of the published characteristic-zero reduction, stated
against the repository's fixed polynomial and fixed Galois-group goal. -/
theorem yamamura_of_alternating_and_nonsquare {n : ℕ} (hn : 0 < n)
    (hD : ¬ IsSquare (Yamamura.truncatedLog n).discr)
    (hA : alternatingRoots (Yamamura.truncatedLog n) ≤ (rootAction (Yamamura.truncatedLog n)).range) :
    Nonempty ((Yamamura.truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) := by
  have hd := truncation_natDegree hn
  obtain ⟨g⟩ := gal_symm_of_alternating_and_nonsquare (hd.symm ▸ hn) hD hA
  exact ⟨g.trans (finCongr hd).permCongrHom⟩

/-- Degree one has a trivial Galois group and needs no discriminant witness. -/
theorem yamamura_one : Nonempty ((Yamamura.truncatedLog 1).Gal ≃* Equiv.Perm (Fin 1)) := by
  let : Unique (Yamamura.truncatedLog 1).Gal := Polynomial.Gal.uniqueGalOfSplits _
    (Splits.of_natDegree_eq_one (truncation_natDegree Nat.one_pos))
  let f : (Yamamura.truncatedLog 1).Gal →* Equiv.Perm (Fin 1) := 1
  exact ⟨MulEquiv.ofBijective f ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun x => ⟨1, Subsingleton.elim (f 1) x⟩⟩⟩

/-- The remaining uniform obligations of the discriminant route, both
only for degrees greater than one. -/
theorem conjecture_of_alternating_and_nonsquare
    (hD : ∀ n : ℕ, 1 < n → ¬ IsSquare (Yamamura.truncatedLog n).discr)
    (hA : ∀ n : ℕ, 1 < n →
      alternatingRoots (Yamamura.truncatedLog n) ≤ (rootAction (Yamamura.truncatedLog n)).range) :
    Yamamura.conjecture := by
  intro n hn
  by_cases h : n = 1
  · subst n
    exact yamamura_one
  · have hn' : 1 < n := by omega
    exact yamamura_of_alternating_and_nonsquare hn (hD n hn') (hA n hn')

end Yamamura.Research.DiscriminantGaloisBridge
