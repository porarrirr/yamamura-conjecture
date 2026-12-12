module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Defs

namespace Yamamura.BinomialContactCover

open scoped BigOperators

/-- Any primitive lower anchor lists every nonidentity parent of an upper
root, irrespective of its contact rank or residue-field degree. -/
public theorem parent_in_anchor_powers {K : Type*} [CommRing K] [IsDomain K]
    {q : ℕ} [NeZero q] {a x : K} (ha : IsPrimitiveRoot a q)
    (hx : x ^ (q * q) = 1) (hparent : x ^ q ≠ 1) :
    ∃ j : ℕ, 0 < j ∧ j < q ∧ x ^ q = a ^ j := by
  have h : (x ^ q) ^ q = 1 := by rw [← pow_mul, hx]
  obtain ⟨j, hj, hj'⟩ := ha.eq_pow_of_pow_eq_one h
  have hj0 : 0 < j := by
    by_contra hn
    have : j = 0 := by omega
    exact hparent (by simpa [this] using hj'.symm)
  exact ⟨j, hj0, hj, hj'.symm⟩

/-- Substituting a chosen lower parent leaves just one binomial fibre remainder. -/
public theorem fold_at_parent {R : Type*} [CommRing R]
    (q : ℕ) (c : ℕ → ℕ → R) (x y : R) (h : x ^ q = y) :
    (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
        c i j * x ^ (i + q * j)) =
    ∑ i ∈ Finset.range q, (∑ j ∈ Finset.range q, c i j * y ^ j) * x ^ i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add, pow_mul, h]
  ring

/-- Cross-multiplication for a balanced Cauchy numerator merge; no
inverse in the coefficient ring is used in the product-tree step. -/
public theorem cauchy_merge {R : Type*} [CommRing R]
    (n₁ n₂ d₁ d₂ u₁ u₂ : R)
    (h₁ : n₁ = d₁*u₁) (h₂ : n₂ = d₂*u₂) :
    n₁*d₂+d₁*n₂ = (d₁*d₂)*(u₁+u₂) := by
  rw [h₁,h₂]
  ring

private theorem rotate_fixed {q : ℕ} (i k : Fin q) :
    (i.val + k.val) % q = i.val ↔ k.val = 0 := by
  by_cases h : i.val + k.val < q
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have hh : q ≤ i.val + k.val := by omega
    have he : (i.val + k.val - q) < q := by omega
    rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt he]
    omega

/-- The diagonal of the wrapped shift T^k is zero for nonconstant powers, and
all ones for k=0. This is the trace input to the relative Newton norm. -/
public theorem binomial_power_trace {R : Type*} [CommRing R]
    {q : ℕ} (k : Fin q) (a : R) :
    Matrix.trace
      (fun i j : Fin q =>
        if (j.val + k.val) % q = i.val then
          if q ≤ j.val + k.val then a else 1
        else 0) = if k.val = 0 then (q : R) else 0 := by
  unfold Matrix.trace
  by_cases h : k.val = 0
  · simp [Matrix.diag, h, Nat.mod_eq_of_lt, Nat.not_le.mpr (Fin.isLt _)]
  · simp [Matrix.diag, rotate_fixed, h]

/-- Parent powers can be processed in inverse pairs. -/
public theorem inverse_parent {K : Type*} [GroupWithZero K]
    (x a : K) (q j : ℕ) (h : x ^ q = a ^ j) :
    x⁻¹ ^ q = a⁻¹ ^ j := by
  simp only [inv_pow, h]

/-- A verified Bézout identity excludes a simultaneous zero after specialization. -/
public theorem bezout_no_common_zero {K : Type*} [CommRing K] [Nontrivial K]
    (f g u v : K) (h : u*f+v*g=1) : ¬ (f=0 ∧ g=0) := by
  rintro ⟨rfl,rfl⟩
  simp at h

/-- Once the cross support is absent, a nonsquare lower norm cannot
become square on multiplication by the upper norm. -/
public theorem nonsquare_mul_of_coprime {a b : ℕ} (hc : a.Coprime b)
    (ha : ¬ IsSquare a) : ¬ IsSquare (a*b) := by
  intro hs
  apply ha
  rw [Nat.isSquare_iff_even_factorization]
  intro p hp
  by_cases hpa : p ∣ a
  · have hpb : ¬ p ∣ b := by
      intro hd
      have h := Nat.dvd_gcd hpa hd
      rw [hc.gcd_eq_one] at h
      exact hp.not_dvd_one h
    have he := Nat.isSquare_iff_even_factorization.mp hs p hp
    simpa [Nat.factorization_mul_apply_of_coprime hc,
      Nat.factorization_eq_zero_of_not_dvd hpb] using he
  · simp [Nat.factorization_eq_zero_of_not_dvd hpa]

end Yamamura.BinomialContactCover
