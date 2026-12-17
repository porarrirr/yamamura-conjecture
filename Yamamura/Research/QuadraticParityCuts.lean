module

public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Yamamura.Research.OddSquareGalois
public import Yamamura.Research.TruncatedLogConductorProduct
import Mathlib.Tactic.Ring

/-! # A quadratic norm test after removing all shared primes

The norm can be given by its two coordinates.  The comparison with the full
conductor product, and the negative sign, are explicit arithmetic hypotheses.
-/

public section
namespace Yamamura.Research.QuadraticParityCuts

open scoped NumberTheorySymbols
open TruncatedLogConductorProduct

/-- Keep the odd multiplicity, not just a prime with negative character. -/
theorem negative_odd {a : ℤ} {t : ℕ} (h : J(a | t) = -1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ J(a | p) = -1 ∧ Odd (t.factorization p) := by
  induction t using Nat.recOnPrimeCoprime with
  | zero => rw [jacobiSym.zero_right] at h; contradiction
  | prime_pow p e hp =>
    rw [jacobiSym.pow_right] at h
    have he : Odd e := by
      rcases Nat.even_or_odd e with ⟨j, hj⟩ | ho
      · rw [hj, pow_add] at h
        have := mul_self_nonneg (J(a | p) ^ j)
        omega
      · exact ho
    have hne : e ≠ 0 := by obtain ⟨j, hj⟩ := he; omega
    have hj : J(a | p) = -1 := by
      rcases jacobiSym.trichotomy a p with hz | ho | hn
      · rw [hz, zero_pow hne] at h; contradiction
      · rw [ho, one_pow] at h; contradiction
      · exact hn
    exact ⟨p, hp, dvd_pow_self p hne, hj, by rwa [Nat.factorization_pow_self hp]⟩
  | coprime u v hu hv huv iu iv =>
    have hu' : u ≠ 0 := by omega
    have hv' : v ≠ 0 := by omega
    rw [jacobiSym.mul_right' a hu' hv'] at h
    have hsign : J(a | u) = -1 ∨ J(a | v) = -1 := by
      rcases jacobiSym.trichotomy a u with h0 | h1 | hn
      · rw [h0, zero_mul] at h; contradiction
      · rw [h1, one_mul] at h; exact Or.inr h
      · exact Or.inl hn
    rcases hsign with hneg | hneg
    · obtain ⟨p, hp, hd, hj, ho⟩ := iu hneg
      refine ⟨p, hp, dvd_mul_of_dvd_left hd v, hj, ?_⟩
      rwa [Nat.factorization_eq_of_coprime_left huv
        ((Nat.mem_primeFactorsList_iff_dvd hu' hp).mpr hd)]
    · obtain ⟨p, hp, hd, hj, ho⟩ := iv hneg
      refine ⟨p, hp, dvd_mul_of_dvd_right hd u, hj, ?_⟩
      rwa [Nat.factorization_eq_of_coprime_right huv
        ((Nat.mem_primeFactorsList_iff_dvd hv' hp).mpr hd)]

/-- The whole Jacobi sign of the norm uses a dual quadratic form. -/
theorem reciprocity {t a : ℕ} {D x y u v : ℤ}
    (ht : t % 4 = 1) (ha : Odd a)
    (hn : (t : ℤ) = x ^ 2 - D * y ^ 2) (hl : (a : ℤ) = u * x + v * y)
    (hu : u.gcd a = 1) (hy : y.gcd a = 1) :
    J((a : ℤ) | t) = J(v ^ 2 - D * u ^ 2 | a) := by
  have he : (u ^ 2 * t : ℤ) ≡ (v ^ 2 - D * u ^ 2) * y ^ 2 [ZMOD (a : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨v * y - u * x, ?_⟩
    rw [hn, hl]
    ring
  have hj := jacobiSym.mod_left' he
  rw [jacobiSym.mul_left, jacobiSym.sq_one' hu, one_mul,
    jacobiSym.mul_left, jacobiSym.sq_one' hy, mul_one] at hj
  exact (jacobiSym.quadratic_reciprocity_one_mod_four' ha ht).trans hj

/-- Saturate the support of B by one gcd. For a prime of B the two
multiplicities coincide, and for any other prime the gcd contributes zero. -/
theorem screened {t B k : ℕ} {a : ℤ} (ht : t ≠ 0) (hb : B ≠ 0) (hk : t ≤ 2 ^ k)
    (h : J(a | t) * J(a | Nat.gcd t (B ^ k)) = -1) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ B ∧ J(a | p) = -1 ∧ Odd (t.factorization p) := by
  have hg : Nat.gcd t (B ^ k) ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ht))
  rw [← jacobiSym.mul_right' a ht hg] at h
  obtain ⟨p, hp, _, hj, ho⟩ := negative_odd h
  rw [Nat.factorization_mul ht hg, Finsupp.add_apply] at ho
  by_cases hd : p ∣ B
  · have le : t.factorization p ≤ k :=
      Nat.factorization_le_of_le_pow (hk.trans (Nat.pow_le_pow_left hp.two_le k))
    have ge : 1 ≤ B.factorization p := (hp.dvd_iff_one_le_factorization hb).mp hd
    have hle : t.factorization p ≤ (B ^ k).factorization p := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact le.trans (Nat.le_mul_of_pos_right k ge)
    rw [Nat.factorization_gcd ht (pow_ne_zero k hb), Finsupp.inf_apply,
      inf_eq_left.mpr hle] at ho
    obtain ⟨j, hj⟩ := ho
    omega
  · have nd : ¬ p ∣ Nat.gcd t (B ^ k) :=
      fun hpg => hd (hp.dvd_of_dvd_pow (hpg.trans (Nat.gcd_dvd_right _ _)))
    rw [Nat.factorization_eq_zero_of_not_dvd nd, add_zero] at ho
    exact ⟨p, hp, hd, hj, ho⟩

/-- An assignment obtained from a coprime basis of the conductor factors.
A prime with odd total valuation survives in exactly one screened norm.
The blocks E need not be prime or squarefree. -/
theorem unique_cut {ι : Type*} {s : Finset ι} {W C : ℕ} {E t c U B : ι → ℕ}
    (hw : W = C ^ 2 * ∏ i ∈ s, E i) (hW : W ≠ 0)
    (hr : ∀ i ∈ s, W = t i * c i ^ 2 * U i)
    (hu : ∀ i ∈ s, U i ∣ B i)
    (he : ∀ i ∈ s, (E i).Coprime (B i))
    (hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E i ∣ B j)
    {p : ℕ} (hp : p.Prime) :
    Odd (W.factorization p) ↔
      ∃! i, i ∈ s ∧ ¬ p ∣ B i ∧ Odd ((t i).factorization p) := by
  have local_iff (i : ι) (hi : i ∈ s) (hd : ¬ p ∣ B i) :
      Odd (W.factorization p) ↔ Odd ((t i).factorization p) := by
    have hn : t i * c i ^ 2 * U i ≠ 0 := (hr i hi) ▸ hW
    have ht := left_ne_zero_of_mul hn
    rw [hr i hi, Nat.factorization_mul ht (right_ne_zero_of_mul hn),
      Nat.factorization_mul (left_ne_zero_of_mul ht) (right_ne_zero_of_mul ht),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd
        (show ¬ p ∣ U i from fun h => hd (h.trans (hu i hi)))]
    simp only [Nat.odd_iff]
    omega
  constructor
  · intro ho
    have hn : C ^ 2 * ∏ i ∈ s, E i ≠ 0 := hw ▸ hW
    have hprod := right_ne_zero_of_mul hn
    have hex : ∃ i ∈ s, p ∣ E i := by
      by_contra! h
      have hzero (i : ι) (hi : i ∈ s) : (E i).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (h i hi)
      rw [hw, Nat.factorization_mul (left_ne_zero_of_mul hn) hprod,
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_prod_apply (Finset.prod_ne_zero_iff.mp hprod),
        Finset.sum_eq_zero hzero, Nat.odd_iff] at ho
      omega
    obtain ⟨i, hi, hd⟩ := hex
    have hnb : ¬ p ∣ B i := fun h =>
      hp.not_dvd_one ((he i hi).gcd_eq_one ▸ Nat.dvd_gcd hd h)
    refine ⟨i, ⟨hi, hnb, (local_iff i hi hnb).mp ho⟩, ?_⟩
    rintro j ⟨hj, hnj, _⟩
    by_contra h
    exact hnj (hd.trans (hcross i hi j hj (Ne.symm h)))
  · rintro ⟨i, ⟨hi, hd, ho⟩, _⟩
    exact (local_iff i hi hd).mpr ho

/-- A negative corrected sign supplies an odd valuation in the *full*
product outside every prime dividing the complementary factor U. -/
theorem full_odd {n t c U B k a : ℕ} {D x y u v : ℤ}
    (hw : (conductorProduct n).natAbs = t * c ^ 2 * U)
    (hc : c ≠ 0) (hb : B ≠ 0) (huB : U ∣ B) (hk : t ≤ 2 ^ k)
    (ht : t % 4 = 1) (ha : Odd a)
    (hn : (t : ℤ) = x ^ 2 - D * y ^ 2) (hl : (a : ℤ) = u * x + v * y)
    (hu : u.gcd a = 1) (hy : y.gcd a = 1)
    (hs : J(v ^ 2 - D * u ^ 2 | a) * J((a : ℤ) | Nat.gcd t (B ^ k)) = -1) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ B ∧ J((a : ℤ) | p) = -1 ∧
      Odd ((conductorProduct n).natAbs.factorization p) := by
  rw [← reciprocity ht ha hn hl hu hy] at hs
  have ht' : t ≠ 0 := by omega
  obtain ⟨p, hp, hd, hj, ho⟩ := screened ht' hb hk hs
  have hU : U ≠ 0 := ne_zero_of_dvd_ne_zero hb huB
  refine ⟨p, hp, hd, hj, ?_⟩
  rw [hw, Nat.factorization_mul (mul_ne_zero ht' (pow_ne_zero 2 hc)) hU,
    Nat.factorization_mul ht' (pow_ne_zero 2 hc), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ U from fun h => hd (h.trans huB)),
    add_zero, two_mul]
  exact ho.add_even ⟨_, rfl⟩

/-- Application to the fixed harmonic polynomial. -/
theorem symmetric {m t c U B k a : ℕ} {D x y u v : ℤ} (hm : 3 ≤ m) (hm' : Odd m)
    (hw : (conductorProduct (m ^ 2)).natAbs = t * c ^ 2 * U)
    (hc : c ≠ 0) (hb : B ≠ 0) (huB : U ∣ B) (hk : t ≤ 2 ^ k)
    (ht : t % 4 = 1) (ha : Odd a)
    (hn : (t : ℤ) = x ^ 2 - D * y ^ 2) (hl : (a : ℤ) = u * x + v * y)
    (hu : u.gcd a = 1) (hy : y.gcd a = 1)
    (hs : J(v ^ 2 - D * u ^ 2 | a) * J((a : ℤ) | Nat.gcd t (B ^ k)) = -1) :
    Nonempty ((truncatedLog (m ^ 2)).Gal ≃* Equiv.Perm (Fin (m ^ 2))) := by
  obtain ⟨p, _, _, _, ho⟩ := full_odd hw hc hb huB hk ht ha hn hl hu hy hs
  exact (OddSquare.galois_iff hm).mpr
    (discr_not_isSquare_of_odd_conductorProduct (pow_two m) hm' ho)

end Yamamura.Research.QuadraticParityCuts
