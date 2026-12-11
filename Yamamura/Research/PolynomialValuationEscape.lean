module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.Nat.Factorization.Basic

public section

namespace Yamamura.PolynomialValuationEscape

open Polynomial

/-- A residual cyclotomic factor of degree d forces the conductor to divide p^d−1. -/
theorem conductor_dvd_of_factor {p m : ℕ} [Fact p.Prime]
    [NeZero (m : ZMod p)] {f : (ZMod p)[X]}
    (hi : Irreducible f) (h : f ∣ cyclotomic m (ZMod p)) :
    m ∣ p ^ f.natDegree - 1 := by
  let a := AdjoinRoot.root f
  let i := AdjoinRoot.of f
  have hI : Fact (Irreducible f) := ⟨hi⟩
  have hm : NeZero (m : AdjoinRoot f) :=
    ⟨by simpa using (i.injective.ne (NeZero.ne (m : ZMod p)))⟩
  have hr : (cyclotomic m (AdjoinRoot f)).IsRoot a := by
    rw [← map_cyclotomic _ i]
    exact (AdjoinRoot.isRoot_root f).dvd (map_dvd i h)
  have hprim := isRoot_cyclotomic_iff.mp hr
  have ha : a ≠ 0 := by
    intro h
    have hp : m ≠ 0 := by
      intro hz
      subst m
      exact NeZero.ne ((0 : ℕ) : ZMod p) (by simp)
    have he := hprim.pow_eq_one
    rw [h, zero_pow hp] at he
    exact zero_ne_one he
  have hdvd : f ∣ X ^ p ^ f.natDegree - X := by
    have hh := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X
      (n := f.natDegree)).mp (dvd_refl _)
    simpa only [Nat.card_zmod] using hh
  have heval := ((AdjoinRoot.isRoot_root f).dvd (map_dvd i hdvd)).eq_zero
  have he : a ^ p ^ f.natDegree = a := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, eval_sub,
      eval_pow, eval_X, sub_eq_zero] using heval
  have hpos : 0 < p ^ f.natDegree := pow_pos (Fact.out : p.Prime).pos _
  have hpwr : a ^ (p ^ f.natDegree - 1) = 1 := by
    apply mul_right_cancel₀ ha
    rw [← pow_succ, Nat.sub_add_cancel hpos, he, one_mul]
  exact hprim.dvd_of_pow_eq_one _ hpwr

/-- A zero resultant forces one positive residue degree no larger than the band. -/
theorem conductor_dvd_of_resultant_zero {p m : ℕ} [Fact p.Prime]
    [NeZero (m : ZMod p)] {K : (ZMod p)[X]}
    (hk : K ≠ 0) (hz : K.resultant (cyclotomic m (ZMod p)) = 0) :
    ∃ d, 0 < d ∧ d ≤ K.natDegree ∧ m ∣ p ^ d - 1 := by
  classical
  have hnc := (resultant_eq_zero_iff.mp hz).2
  by_contra! hn
  apply hnc
  apply IsRelPrime.isCoprime
  intro g hg hgm
  by_contra hgu
  have hg0 : g ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hg
    exact hk hg
  obtain ⟨f, hfi, hfg⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  exact hn f.natDegree hfi.natDegree_pos
    (natDegree_le_of_dvd (hfg.trans hg) hk) (conductor_dvd_of_factor hfi (hfg.trans hgm))

/-- A collision at any candidate prime is stored in one finite integer product. -/
theorem conductor_dvd_budget {p m B d : ℕ}
    (hp : p.Prime) (hpB : p ≤ B) (hd : 0 < d) (hdp : d ≤ p - 2)
    (h : m ∣ p ^ d - 1) :
    m ∣ ∏ r ∈ (Finset.range (B + 1)).filter Nat.Prime,
              ∏ f ∈ Finset.Icc 1 (r - 2), (r ^ f - 1) := by
  have hinner : p ^ d - 1 ∣ ∏ f ∈ Finset.Icc 1 (p - 2), (p ^ f - 1) :=
    Finset.dvd_prod_of_mem (fun f : ℕ => p ^ f - 1) (Finset.mem_Icc.mpr ⟨hd, hdp⟩)
  have houter : (∏ f ∈ Finset.Icc 1 (p - 2), (p ^ f - 1)) ∣
      ∏ r ∈ (Finset.range (B + 1)).filter Nat.Prime,
        ∏ f ∈ Finset.Icc 1 (r - 2), (r ^ f - 1) :=
    Finset.dvd_prod_of_mem (fun r : ℕ => ∏ f ∈ Finset.Icc 1 (r - 2), (r ^ f - 1))
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpB), hp⟩)
  exact h.trans (hinner.trans houter)

/-- The prime-support budget needs the various large roots only once. -/
theorem distinct_prime_product_le {N : ℕ} (hN : 0 < N) {S : Finset ℕ}
    (h : ∀ q ∈ S, q.Prime ∧ q ∣ N) : ∏ q ∈ S, q ≤ N := by
  have hs : S ⊆ N.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨(h q hq).1, (h q hq).2, hN.ne'⟩
  exact Nat.le_of_dvd hN ((Finset.prod_dvd_prod_of_subset _ _ _ hs).trans
    (Nat.prod_primeFactors_dvd N))

end Yamamura.PolynomialValuationEscape
