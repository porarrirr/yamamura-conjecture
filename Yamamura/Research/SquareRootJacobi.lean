module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators NumberTheorySymbols
open Finset Polynomial

namespace Yamamura.Research.SquareRootJacobi

/-- An invariant coefficient outside the kernel degrees vanishes even over a composite ring. -/
theorem invariantCoefficient {R : Type*} [CommRing R] (w c : R) (i : ℕ)
    (hu : IsUnit (w^i-1)) (h : w^i*c=c) : c=0 := by
  have H : (w^i-1)*c=0 := by rw [sub_mul, h, one_mul, sub_self]
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at H
  calc
    c = (↑u⁻¹ : R) * ((↑u : R)*c) := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = 0 := by rw [H,mul_zero]

/-- Once the smaller roots split, substitution factors the entire torsion polynomial into binomials. -/
theorem fiberFactorization {R : Type*} [CommRing R] {s h : ℕ} (roots : ℕ → R)
    (hr : (∏ j ∈ range s, (X-C (roots j) : R[X])) = X^s-1) :
    (∏ j ∈ range s, ((X:R[X])^h-C (roots j))) = X^(s*h)-1 := by
  have H := congrArg (fun P : R[X] => P.comp (X^h)) hr
  simpa [Polynomial.prod_comp, sub_comp, pow_comp, ← pow_mul, Nat.mul_comm] using H

/-- Reciprocal Jacobi evaluation kills the power of two for probes 1 modulo 8. -/
theorem reciprocalOddPart (C D e : ℕ) (hc : C%8=1) (hd : Odd D) :
    J((2:ℤ)^e*(D:ℤ) | C) = J((C:ℤ) | D) := by
  have oddC : Odd C := Nat.odd_iff.mpr (by omega)
  have h2 : J(2 | C)=1 := by
    rw [jacobiSym.at_two oddC, ZMod.χ₈_nat_eq_if_mod_eight, hc]
    simp [Nat.mod_two_ne_zero.mpr (Nat.odd_iff.mp oddC)]
  rw [jacobiSym.mul_left, jacobiSym.pow_left, h2, one_pow, one_mul]
  exact jacobiSym.quadratic_reciprocity_one_mod_four' hd (by omega)

/-- A prime at which the probe is 1 has zero screening bit. -/
theorem neutralPrime (C p : ℕ) (hC : C%4=1) (hp : Odd p) (h : C%p=1) :
    J((p:ℤ) | C)=1 := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hp hC, jacobiSym.mod_left]
  rw [← Int.natCast_emod, h]
  exact jacobiSym.one_left p

theorem jacobiFinsetProd {I : Type*} (C : ℤ) (s : Finset I) (f : I → ℕ)
    (hn : ∀ i ∈ s, f i ≠ 0) :
    J(C | ∏ i ∈ s, f i) = ∏ i ∈ s, J(C | f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih =>
    have h0 := hn j (mem_insert_self j u)
    have h1 : ∀ i ∈ u, f i ≠ 0 := fun i hi => hn i (mem_insert_of_mem hi)
    rw [prod_insert hj, prod_insert hj,
      jacobiSym.mul_right' _ h0 (Finset.prod_ne_zero_iff.mpr h1), ih h1]

/-- A negative rational character outside a neutral screen gives an actual odd prime exponent. -/
theorem negativeForcesOdd (C D B : ℕ) (hn : D ≠ 0) (hcop : Nat.Coprime C D)
    (screen : ∀ p, p.Prime → p ∣ D → p≤B → J((C:ℤ) | p)=1)
    (negative : J((C:ℤ) | D) = -1) :
    ∃ p, p.Prime ∧ B<p ∧ ¬Even (D.factorization p) := by
  classical
  by_contra! h
  have hprod := Nat.prod_factorization_pow_eq_self hn
  change (∏ p ∈ D.factorization.support, p ^ D.factorization p)=D at hprod
  have hnz : ∀ p ∈ D.factorization.support, p ^ D.factorization p≠0 :=
    fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← hprod, jacobiFinsetProd (C:ℤ) D.factorization.support _ hnz] at negative
  have H : ∏ p ∈ D.factorization.support, J((C:ℤ) | p^D.factorization p)=1 := by
    apply Finset.prod_eq_one
    intro p hp
    have prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ D := Nat.dvd_of_mem_primeFactors hp
    rw [jacobiSym.pow_right]
    by_cases hsmall : p≤B
    · rw [screen p prime hdvd hsmall, one_pow]
    · obtain ⟨k,hk⟩ := h p prime (lt_of_not_ge hsmall)
      have hgcd : (C:ℤ).gcd p=1 := by
        rw [Int.gcd_natCast_natCast]
        exact (hcop.coprime_dvd_right hdvd).gcd_eq_one
      rw [hk, pow_add, ← mul_pow, ← sq, jacobiSym.sq_one hgcd, one_pow]
  exact (by decide : (1:ℤ)≠ -1) (H.symm.trans negative)

/-- Multiplying probes cancels exactly the selected screen entries. -/
theorem screenSum {P J V : Type*} [DecidableEq P] [AddCommMonoid V]
    [Module (ZMod 2) V] (places excluded : Finset P) (probes : Finset J)
    (weights : J → P → ZMod 2) (cols : P → V)
    (h : ∀ p ∈ excluded, (∑ j ∈ probes, weights j p)=0) :
    (∑ j ∈ probes, ∑ p ∈ places, (weights j p) • cols p)
      = ∑ p ∈ places.filter (fun p => p∉excluded), (∑ j ∈ probes, weights j p) • cols p := by
  classical
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_smul]
  by_cases hp : p∈excluded
  · simp [hp,h p hp]
  · simp [hp]

/-- Basis coefficient masks suffice to recover the full rational parity span. -/
theorem spanProbeRows {P J V : Type*} [Fintype P] [DecidableEq P] [AddCommMonoid V]
    [Module (ZMod 2) V] (weights : J → P → ZMod 2) (cols : P → V)
    (h : ∀ p, ∃ j, ∀ q, weights j q=if q=p then 1 else 0) :
    Submodule.span (ZMod 2) (Set.range fun j => ∑ p, weights j p • cols p) =
      Submodule.span (ZMod 2) (Set.range cols) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨p,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    obtain ⟨j,hj⟩ := h p
    apply Submodule.subset_span
    refine ⟨j,?_⟩
    simp [hj,ite_smul]

/-- The simple quantitative inequality needed after the quadratic Weil bound. -/
theorem weilGap (s x d : ℝ) (_hs : 1≤s) (hd : 1≤d) (hds : d≤s-1)
    (hx : s<x) : d+(d-1)*x < x^2 := by
  have h1 : 0≤x := by linarith
  have h2 : 0≤(s-1-d)*x := mul_nonneg (by linarith) h1
  have h3 : 0≤x*(x-s) := mul_nonneg h1 (by linarith)
  nlinarith

/-- All nonzero vectors are detected by the given rows. -/
def detectsAll (d : ℕ) (rows : List ℕ) : Bool :=
  (List.range (2^d-1)).all fun j =>
    rows.any fun r =>
      (List.range d).foldl
        (fun b i => xor b ((j+1).testBit i && r.testBit i)) false

theorem compositeRankEight :
    detectsAll 8 [130,109,247,119,211,240,181,8]=true ∧
    detectsAll 8 [234,103,118,8,178,165,135,76]=true ∧
    detectsAll 8 [230,94,240,246,104,123,239,73]=true := by decide +kernel

end Yamamura.Research.SquareRootJacobi
