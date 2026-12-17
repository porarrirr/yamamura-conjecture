module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! # Removing unneeded extension degrees from a geometric resultant

A period for every degree up to deg f can impose spurious congruences.
A gcd with a smaller Frobenius polynomial allows that degree to be skipped.
-/

noncomputable section
public section

namespace Yamamura.Research.IsolatedFourth

open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [Finite K]

/-- The gcd at j has no root of degree j if it already divides a
strictly earlier positive Frobenius polynomial. -/
def Skip (f : K[X]) (j : ℕ) : Prop :=
  ∃ i : ℕ, 0 < i ∧ i < j ∧
    EuclideanDomain.gcd f (X ^ (Nat.card K ^ j) - X) ∣ (X ^ (Nat.card K ^ i) - X : K[X])

theorem no_factor {f g : K[X]} (hg : Irreducible g) (hd : g ∣ f)
    (hs : Skip f g.natDegree) : False := by
  obtain ⟨i, hi, hlt, h⟩ := hs
  have hd' : g ∣ (X ^ (Nat.card K ^ g.natDegree) - X : K[X]) :=
    hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
  have hgi := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
    ((EuclideanDomain.dvd_gcd hd hd').trans h)
  exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hi hgi)

/-- It suffices to impose the power congruences outside the skipped degrees. -/
theorem fixed_root {f : K[X]} (hf : f ≠ 0) {s : ℕ} (hs : 0 < s)
    (hc : ∀ j, 0 < j → j ≤ f.natDegree →
      Nat.card K ^ j - 1 ∣ s - 1 ∨ Skip f j)
    {E : Type*} [Field E] [Algebra K E] (x : E) (hx : aeval x f = 0) :
    x ^ s = x := by
  have ha : IsAlgebraic K x := ⟨f, hf, hx⟩
  have hi := minpoly.irreducible ha.isIntegral
  have hd := minpoly.dvd K x hx
  let j := (minpoly K x).natDegree
  obtain hper | hbad := hc j hi.natDegree_pos (natDegree_le_of_dvd hd hf)
  · have hdiv : minpoly K x ∣ (X ^ (Nat.card K ^ j) - X : K[X]) :=
      hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
    have hpow : x ^ (Nat.card K ^ j) = x := by
      simpa only [map_sub, map_pow, aeval_X, sub_eq_zero] using
        aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (minpoly.aeval K x)
    by_cases hx0 : x = 0
    · simp [hx0, zero_pow hs.ne']
    have hq : 0 < Nat.card K ^ j := pow_pos Nat.card_pos _
    have hunit : x ^ (Nat.card K ^ j - 1) = 1 := by
      apply mul_right_cancel₀ hx0
      rw [← pow_succ, Nat.sub_add_cancel hq, hpow, one_mul]
    obtain ⟨a, ha'⟩ := hper
    calc
      _ = x ^ ((s-1)+1) := by rw [Nat.sub_add_cancel hs]
      _ = x := by rw [pow_succ, ha', pow_mul, hunit, one_pow, one_mul]
  · exact (no_factor hi hd hbad).elim

/-- Geometric resultant one, allowing repeated roots of f and omitted degrees. -/
theorem resultant_one {f : K[X]} (hf : f.Monic) {s : ℕ} (hs : 0 < s)
    (h1 : f.eval 1 = 0 → (s : K) = 1)
    (hc : ∀ j, 0 < j → j ≤ f.natDegree →
      Nat.card K ^ j - 1 ∣ s - 1 ∨ Skip f j) :
    f.resultant (∑ i ∈ Finset.range s, X ^ i) = 1 := by
  let E := SplittingField f
  let φ := algebraMap K E
  let G : K[X] := ∑ i ∈ Finset.range s, X ^ i
  apply φ.injective
  change φ (f.resultant G f.natDegree G.natDegree) = φ 1
  rw [← resultant_map_map, map_one, ← hf.natDegree_map φ,
    resultant_eq_prod_eval _ _ _ natDegree_map_le (SplittingField.splits f),
    (hf.map φ).leadingCoeff, one_pow, one_mul]
  refine Multiset.prod_eq_one ?_
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
  have hr : aeval x f = 0 := by
    rw [aeval_def, ← eval_map]
    exact (mem_roots (hf.map φ).ne_zero).mp hx
  have he : (G.map φ).eval x = ∑ i ∈ Finset.range s, x ^ i := by
    simp [G, Polynomial.map_sum]
  rw [he]
  by_cases h : x = 1
  · subst x
    have hd : f.eval 1 = 0 := by
      apply φ.injective
      rw [map_zero, ← eval_map_apply, map_one]
      exact (mem_roots (hf.map φ).ne_zero).mp hx
    simpa using congrArg φ (h1 hd)
  · apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum_mul, fixed_root hf.ne_zero hs hc x hr, one_mul]

end Yamamura.Research.IsolatedFourth
