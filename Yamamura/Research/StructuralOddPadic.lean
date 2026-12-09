module

public import Yamamura.Research.StructuralOddAction
public import Yamamura.Research.StructuralOddFactor
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.LinearCombination

public noncomputable section

open Polynomial
open scoped Classical

namespace Yamamura.Research.StructuralOdd

/-- The algebraic step at the end of a p-adic double-root argument:
a completed-square parameter of odd valuation gives a nonsplit
separable quadratic. The square is centered at any element of `ℚ_p`. -/
theorem odd_valuation_quadratic_irreducible (p : ℕ) [Fact p.Prime]
    (a b : ℚ_[p]) (hb : Odd b.valuation) :
    Irreducible ((X - C a)^2 - C b) := by
  let q : ℚ_[p][X] := (X - C a)^2 - C b
  have hdeg : q.natDegree = 2 := by
    unfold q
    rw [natDegree_sub_C, natDegree_pow, natDegree_X_sub_C]
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
  intro x hx
  change q.eval x = 0 at hx
  have hEq : (x-a)^2 = b := by
    simpa [q,sub_eq_zero] using hx
  have hval := congrArg Padic.valuation hEq
  rw [Padic.valuation_pow] at hval
  obtain ⟨k,hk⟩ := hb
  omega

/-- Once a p-adic local factorization has been constructed, a single
odd-valuation quadratic pair with split complement gives an actual global
transposition. This does not claim such a factorization for every degree. -/
theorem global_swap_of_padic_quadratic (p : ℕ) [Fact p.Prime]
    (f : ℚ[X]) (a b : ℚ_[p]) (r : ℚ_[p][X])
    (h : f.map (algebraMap ℚ ℚ_[p]) = ((X-C a)^2-C b)*r)
    (hr0 : r ≠ 0) (hrS : r.Splits) (hb : Odd b.valuation) :
    ∃ g : f.Gal, (globalAction f g).IsSwap := by
  let q : ℚ_[p][X] := (X-C a)^2-C b
  have hi : Irreducible q := odd_valuation_quadratic_irreducible p a b hb
  have hdeg : q.natDegree = 2 := by
    unfold q
    rw [natDegree_sub_C, natDegree_pow, natDegree_X_sub_C]
  exact exists_global_swap_of_quadratic_factor f q r h hr0 hi hi.separable hdeg hrS

/-- An odd-valuation quadratic stays irreducible over a normed p-adic
extension whose nonzero norms are still integral powers of p. This is
the value-group hypothesis needed for unramified extensions, with no
restriction on their degree. -/
theorem odd_valuation_quadratic_irreducible_of_discrete_norm
    (p : ℕ) [Fact p.Prime] {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L]
    (hL : ∀ x : L, x ≠ 0 → ∃ k : ℤ, ‖x‖ = (p : ℝ)^k)
    (a : L) (b : ℚ_[p]) (hb : Odd b.valuation) :
    Irreducible ((X - C a)^2 - C (algebraMap ℚ_[p] L b)) := by
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, Padic.valuation_zero] at hb
    exact (by decide : ¬ Odd (0 : ℤ)) hb
  let q : L[X] := (X-C a)^2-C (algebraMap ℚ_[p] L b)
  have hdeg : q.natDegree = 2 := by
    unfold q
    rw [natDegree_sub_C, natDegree_pow, natDegree_X_sub_C]
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
  intro x hx
  change q.eval x = 0 at hx
  have hEq : (x-a)^2 = algebraMap ℚ_[p] L b := by
    simpa [q,sub_eq_zero] using hx
  have hx0 : x - a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hEq
    exact hb0 ((algebraMap ℚ_[p] L).injective (by simpa using hEq.symm))
  obtain ⟨k,hk⟩ := hL _ hx0
  have hnorm := congrArg norm hEq
  rw [norm_pow, hk, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hb0,
    ← zpow_natCast, ← zpow_mul] at hnorm
  have hp : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := (zpow_right_injective₀ (zero_lt_one.trans hp) hp.ne') hnorm
  obtain ⟨j,hj⟩ := hb
  omega

/-- The split-complement p-adic criterion works over any extension with
the same discrete norm group, including even-degree unramified extensions. -/
theorem global_swap_of_padic_quadratic_after_discrete_basechange
    (p : ℕ) [Fact p.Prime] {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[p] L]
    (hL : ∀ x : L, x ≠ 0 → ∃ k : ℤ, ‖x‖ = (p : ℝ)^k)
    (f : ℚ[X]) (a : L) (b : ℚ_[p]) (r : L[X])
    (h : f.map (algebraMap ℚ L) = ((X-C a)^2-C (algebraMap ℚ_[p] L b))*r)
    (hr0 : r ≠ 0) (hrS : r.Splits) (hb : Odd b.valuation) :
    ∃ g : f.Gal, (globalAction f g).IsSwap := by
  have hi := odd_valuation_quadratic_irreducible_of_discrete_norm p hL a b hb
  have hd : ((X-C a)^2-C (algebraMap ℚ_[p] L b)).natDegree = 2 := by
    rw [natDegree_sub_C, natDegree_pow, natDegree_X_sub_C]
  exact exists_global_swap_of_quadratic_factor f _ r h hr0 hi hi.separable hd hrS

/-- A two-term Newton edge without a Newton-polygon API. If the linear
coefficient is no larger than the constant coefficient, the quadratic
coefficient is a unit, and the higher-tail value is integral, every
root of norm less than one balances the constant and quadratic terms. -/
theorem norm_sq_of_quadratic_cluster {L : Type*} [NormedField L] [IsUltrametricDist L]
    (c₀ c₁ c₂ t u : L) (hc₀ : c₀ ≠ 0) (hc₁ : ‖c₁‖ ≤ ‖c₀‖)
    (hc₂ : ‖c₂‖ = 1) (ht : ‖t‖ < 1) (hu : ‖u‖ ≤ 1)
    (h : c₀ + c₁*t + c₂*t^2 + t^3*u = 0) : ‖t‖^2 = ‖c₀‖ := by
  have ht0 : t ≠ 0 := by
    intro hz
    subst t
    simp [hc₀] at h
  have htn := norm_pos_iff.mpr ht0
  have hc₀n := norm_pos_iff.mpr hc₀
  have h₁ : ‖c₁*t‖ < ‖c₀‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc₁ htn.le).trans_lt (by nlinarith)
  have h₂ : ‖c₂*t^2‖ = ‖t‖^2 := by rw [norm_mul, norm_pow, hc₂, one_mul]
  have h₃ : ‖t^3*u‖ < ‖t‖^2 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) hu).trans_lt
      (by simpa [pow_succ] using (mul_lt_mul_of_pos_left ht (sq_pos_of_pos htn)))
  have lower (x y z : L) {d : ℝ}
      (hx : ‖x‖ < d) (hy : ‖y‖ < d) (hz : ‖z‖ < d) : ‖x+y+z‖ < d :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)) hz)
  rcases lt_trichotomy (‖t‖^2) ‖c₀‖ with hlt | heq | hgt
  · have eq : c₀ = -(c₁*t+c₂*t^2+t^3*u) := by
      linear_combination h
    have hc := congrArg norm eq
    rw [norm_neg] at hc
    exact ((lt_irrefl ‖c₀‖) (hc.trans_lt (lower _ _ _ h₁ (h₂.trans_lt hlt)
      (h₃.trans hlt)))).elim
  · exact heq
  · have eq : c₂*t^2 = -(c₀+c₁*t+t^3*u) := by
      linear_combination h
    have hc := congrArg norm eq
    rw [h₂, norm_neg] at hc
    exact ((lt_irrefl (‖t‖^2)) (hc.trans_lt (lower _ _ _ hgt (h₁.trans hgt) h₃))).elim

end Yamamura.Research.StructuralOdd
