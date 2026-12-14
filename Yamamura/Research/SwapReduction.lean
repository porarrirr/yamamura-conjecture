module

public import Yamamura.Research.DiscriminantGaloisBridge
import all Yamamura.Research.DiscriminantGaloisBridge
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.NumberTheory.NumberField.Basic

/-! # Detecting a transposition by counting simple roots of an integral model

The model can be obtained by multiplying all roots by a common rational scalar.
There is no need to classify the other irreducible factors, assume a splitting
prime in the splitting field, or appeal to a cycle-type oracle.
-/

public noncomputable section
namespace Yamamura.Research.SwapReduction

open Polynomial NumberField DiscriminantGaloisBridge

private theorem fixed_value {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    (ϕ : ZMod p →+* K) {y : K} (h : y ^ p = y) :
    ∃ a : ZMod p, ϕ a = y := by
  have hs := Polynomial.splits_X_pow_char_sub_X (ZMod p) p
  have hm : y ∈ ((X ^ p - X : (ZMod p)[X]).map ϕ).roots := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, mem_roots
      (X_pow_sub_X_ne_zero hp.out.one_lt)]
    simp [IsRoot, h]
  rw [hs.roots_map] at hm
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hm
  exact ⟨a, ha⟩

private theorem swap_of_reduced_roots {p : ℕ} [Fact p.Prime]
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (ϕ : ZMod p →+* K)
    (π : Equiv.Perm ι) (r : ι → K) (fr : ∀ i, r (π i) = r i ^ p)
    (f : (ZMod p)[X]) (hprod : f.map ϕ = ∏ i, (X - C (r i)))
    (s : Finset (ZMod p)) (hs : s.card + 2 = Fintype.card ι)
    (hroot : ∀ a, f.eval a = 0 ↔ a ∈ s)
    (hsimple : ∀ a ∈ s, f.derivative.eval a ≠ 0) :
    π.IsSwap := by
  classical
  have hv (i) : (f.map ϕ).eval (r i) = 0 := by
    rw [hprod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have unique (i j : ι) (a : ZMod p) (ha : a ∈ s)
      (hi : r i = ϕ a) (hj : r j = ϕ a) : i = j := by
    by_contra hne
    have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
    have hne0 : (f.map ϕ).derivative.eval (ϕ a) ≠ 0 := by
      rw [derivative_map, eval_map_apply]
      exact (map_ne_zero_iff ϕ ϕ.injective).mpr (hsimple a ha)
    apply hne0
    rw [hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hji]
    simp [derivative_mul, hi, hj]
  have image (i) (hi : i ∈ π.supportᶜ) : r i ∈ s.image ϕ := by
    have hfix : π i = i := by simpa [Equiv.Perm.mem_support] using hi
    obtain ⟨a, ha⟩ := fixed_value ϕ ((fr i).symm.trans (congrArg r hfix))
    refine Finset.mem_image.mpr ⟨a, (hroot a).mp ?_, ha⟩
    apply ϕ.injective
    rw [map_zero, ← eval_map_apply, ha, hv]
  have hc : π.supportᶜ.card = (s.image ϕ).card := by
    refine Finset.card_bij (fun i _ => r i) image ?_ ?_
    · intro i hi j _ he
      obtain ⟨a, ha, h⟩ := Finset.mem_image.mp (image i hi)
      exact unique i j a ha h.symm (he.symm.trans h.symm)
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have hx : (f.map ϕ).eval (ϕ a) = 0 := by
        rw [eval_map_apply, (hroot a).mpr ha, map_zero]
      rw [hprod, eval_prod, Finset.prod_eq_zero_iff] at hx
      obtain ⟨i, _, hi⟩ := hx
      have hi' : r i = ϕ a := by symm; simpa [sub_eq_zero] using hi
      have hfix : π i = i := unique _ _ a ha (by rw [fr, hi', ← map_pow, ZMod.pow_card]) hi'
      exact ⟨i, by simp [Equiv.Perm.mem_support, hfix], hi'⟩
  rw [Finset.card_image_of_injective _ ϕ.injective] at hc
  have hc' := Finset.card_add_card_compl π.support
  apply Equiv.Perm.card_support_eq_two.mp
  omega

private theorem model_prod {ι K : Type*} [Fintype ι] [Field K]
    (H : ℤ[X]) (hm : H.Monic) (hd : H.natDegree = Fintype.card ι)
    (x : ι → 𝓞 K) (xi : Function.Injective (fun i => (x i : K)))
    (hx : ∀ i, aeval (x i : K) H = 0) :
    H.map (algebraMap ℤ (𝓞 K)) = ∏ i, (X - C (x i)) := by
  apply Polynomial.map_injective (algebraMap (𝓞 K) K) (fun _ _ h => Subtype.ext h)
  rw [map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  let r : ι → K := fun i => (x i : K)
  have hdiv : ∏ i, (X - C (r i)) ∣ H.map (algebraMap ℤ K) := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ h => pairwise_coprime_X_sub_C xi h)
      (fun i _ => dvd_iff_isRoot.mpr ?_)
    rw [IsRoot, eval_map_algebraMap]
    exact hx i
  have he := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (monic_prod_X_sub_C r Finset.univ) hdiv
    (by rw [hm.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, hd])
  rw [(hm.map _).leadingCoeff, C_1, one_mul] at he
  exact he

set_option maxHeartbeats 1200000 in
/-- A separable rational polynomial has a transposition if some monic integral
model of the same degree has exactly two fewer prime-field roots than its
degree and all its prime-field roots are simple. The preimage of the putative
transposition is an automorphism of the actual rational splitting field. -/
theorem exists_swap_of_simple_roots {p : ℕ} [hp : Fact p.Prime]
    {f : ℚ[X]} [DecidableEq (f.rootSet f.SplittingField)] (hf : f.Separable) (H : ℤ[X]) (hm : H.Monic) (hd : H.natDegree = f.natDegree)
    (c : ℚ) (hc : c ≠ 0)
    (hr : ∀ y : f.rootSet f.SplittingField,
      aeval (algebraMap ℚ f.SplittingField c * (y : f.SplittingField)) H = 0)
    (s : Finset (ZMod p)) (hs : s.card + 2 = f.natDegree)
    (hroot : ∀ a, (H.map (Int.castRingHom (ZMod p))).eval a = 0 ↔ a ∈ s)
    (hsimple : ∀ a ∈ s, (H.map (Int.castRingHom (ZMod p))).derivative.eval a ≠ 0) :
    ∃ g ∈ (rootAction f).range, g.IsSwap := by
  classical
  let K := f.SplittingField
  let : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  let : IsGalois ℚ K := IsGalois.of_separable_splitting_field hf
  let : NumberField K := NumberField.of_module_finite ℚ K
  let := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  let := Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
  let P := Ideal.span {(p : ℤ)}
  have : P.IsMaximal := (Nat.prime_iff_prime_int.mp hp.out).isMaximal_span_singleton
  obtain ⟨Q, hQ, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) P
  have hqp : Q.under ℤ = P := hover.over.symm
  have hq0 : Q ≠ ⊥ := by
    have hmem : algebraMap ℤ (𝓞 K) p ∈ Q := by
      change (p : ℤ) ∈ Q.under ℤ
      rw [hqp]
      exact Ideal.subset_span (Set.mem_singleton _)
    intro he
    rw [he, Ideal.mem_bot, map_natCast] at hmem
    exact hp.out.ne_zero (Nat.cast_eq_zero.mp hmem)
  let : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hq0
  let := Ideal.Quotient.field Q
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) Q
  let ϕ : ZMod p →+* (𝓞 K ⧸ Q) :=
    (algebraMap (ℤ ⧸ P) _).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  let x : f.rootSet K → 𝓞 K :=
    fun i => ⟨algebraMap ℚ K c * (i : K), H, hm, hr i⟩
  let π := rootAction f (Gal.restrict f K σ)
  have hcard : Fintype.card (f.rootSet K) = f.natDegree :=
    card_rootSet_eq_natDegree hf (SplittingField.splits f)
  have hx : Function.Injective (fun i => (x i : K)) :=
    fun _ _ h => Subtype.ext (mul_left_cancel₀
      ((map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr hc) h)
  have hprod := model_prod H hm (hd.trans hcard.symm) x hx hr
  let θ := Ideal.Quotient.mk Q
  refine ⟨π, ⟨Gal.restrict f K σ, rfl⟩, swap_of_reduced_roots ϕ π (fun i => θ (x i))
    ?_ _ ?_ s (hs.trans hcard.symm) hroot hsimple⟩
  · intro i
    have hact : x (π i) = σ • x i := by
      apply Subtype.ext
      change algebraMap ℚ K c * (π i : K) = algebraMap (𝓞 K) K (galRestrict ℤ ℚ K (𝓞 K) σ (x i))
      rw [algebraMap_galRestrict_apply]
      change algebraMap ℚ K c * (π i : K) = σ (algebraMap ℚ K c * (i : K))
      rw [map_mul, σ.commutes]
      exact congrArg (_ * ·) (Gal.galActionHom_restrict f K σ i)
    have hpow : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
      rw [hqp, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
        Nat.card_eq_fintype_card, ZMod.card]
    have he := hσ (x i)
    rw [hpow] at he
    rw [hact, ← map_pow]
    exact Ideal.Quotient.eq.mpr he
  · have he := congrArg (Polynomial.map θ) hprod
    rw [map_map, Polynomial.map_prod] at he
    simp only [Polynomial.map_sub, map_X, map_C] at he
    rw [map_map, show ϕ.comp (Int.castRingHom (ZMod p)) =
      θ.comp (algebraMap ℤ (𝓞 K)) by ext z; simp]
    exact he

end Yamamura.Research.SwapReduction
