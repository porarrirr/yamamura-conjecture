module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic

public section

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators

namespace Yamamura.Research.MixedRamifiedDescent

variable {R : Type*} [CommRing R]

/-- A periodic coefficient word times its exact block-geometric factor. -/
theorem block_sum (c : ℕ → R) (Q m : ℕ) (x : R)
    (hc : ∀ a i, c (a * Q + i) = c i) :
    (∑ i ∈ range (m * Q), c i * x ^ i) =
      (∑ i ∈ range Q, c i * x ^ i) * (∑ a ∈ range m, (x ^ Q) ^ a) := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [Nat.succ_mul, Finset.sum_range_add, hm, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc, pow_add, Nat.mul_comm m Q, pow_mul]
    ring

/-- Only the residue of a unit denominator matters in the modular layer. -/
noncomputable def unitRecip (p Q i : ℕ) : ZMod Q :=
  if p ∣ i then 0 else (i : ZMod Q)⁻¹

theorem unitRecip_periodic (p Q : ℕ) (hp : p ∣ Q) (a i : ℕ) :
    unitRecip p Q (a * Q + i) = unitRecip p Q i := by
  have ha : p ∣ a * Q := dvd_mul_of_dvd_right hp a
  have hd : p ∣ a * Q + i ↔ p ∣ i := (Nat.dvd_add_iff_right ha).symm
  have hc : ((a * Q + i : ℕ) : ZMod Q) = i := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  simp only [unitRecip, hd, hc]

/-- The exact geometric annihilator of a discarded denominator layer. The
condition on the index 0 is built in; the missing upper endpoint is also a
multiple of p and hence has zero coefficient. -/
theorem discarded_layer_factor (p Q m : ℕ) (hp : p ∣ Q) :
    (∑ i ∈ range (m * Q), C (unitRecip p Q i) * (X : (ZMod Q)[X]) ^ i) =
      (∑ i ∈ range Q, C (unitRecip p Q i) * (X : (ZMod Q)[X]) ^ i) *
        (∑ j ∈ range m, ((X : (ZMod Q)[X]) ^ Q) ^ j) := by
  exact block_sum _ _ _ _ (fun a i => congrArg C (unitRecip_periodic p Q hp a i))

/-- Form of the geometric factor after substituting the exponent of a
discarded denominator layer. All layers have the same mixed annihilator. -/
theorem common_mixed_factor (p J s m : ℕ) (hs : s ≤ J) (x : R) :
    (∑ j ∈ range m, (((x ^ (p^s)) ^ (p^(J-s))) ^ j)) =
      ∑ j ∈ range m, (x ^ (p^J)) ^ j := by
  have hj : s + (J-s) = J := Nat.add_sub_of_le hs
  simp only [← pow_mul, ← pow_add, hj]

/-- First correction to reciprocal denominator blocks. The residual term
has the square of the block step, which keeps it out of the next digit. -/
theorem inverse_block_correction {K : Type*} [Field K] (u a : K)
    (hu : u ≠ 0) (hua : u+a ≠ 0) :
    (u+a)⁻¹ = u⁻¹ - a * (u⁻¹)^2 + a^2 * (u⁻¹)^2 * (u+a)⁻¹ := by
  field_simp [hu, hua]
  ring

/-- In a field, a nonidentity tame part makes the full geometric block vanish. -/
theorem geometric_annihilation {K : Type*} [Field K] (x : K) (m : ℕ)
    (hx : x ^ m = 1) (hn : x ≠ 1) : (∑ j ∈ range m, x ^ j) = 0 := by
  have h := geom_sum_mul x m
  rw [hx, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)

/-- Weighted geometric blocks produce the rational factor of the first
finite-dilogarithm correction. -/
theorem weighted_geom (x : R) (m : ℕ) :
    (x-1) * (∑ j ∈ range m, (j : R)*x^j) =
      (m : R)*x^m - x*(∑ j ∈ range m, x^j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ, pow_succ, mul_add]
    rw [ih]
    ring

theorem weighted_at_root {K : Type*} [Field K] (x : K) (m : ℕ)
    (hx : x^m=1) (hn : x ≠ 1) :
    (∑ j ∈ range m, (j : K)*x^j) = (m : K)/(x-1) := by
  apply (eq_div_iff (sub_ne_zero.mpr hn)).mpr
  rw [mul_comm, weighted_geom, hx, geometric_annihilation x m hx hn]
  ring

/-- If the first omitted unit layer has height r+1, both its denominator
scale and its block cancellation contribute to the mixed precision. -/
theorem doubled_precision (e r L : ℕ) (h : r + 1 ≤ L) :
    e + 2*r + 2 ≤ (e + L) + L := by omega

/-- Multiplication by a polynomial in X^d preserves each exponent class;
this checks the repeated lower-block relation modulo the composed factor. -/
theorem block_comp_divisibility (Q A B W : R[X]) (d i : ℕ) (h : Q ∣ A*B-W) :
    Q.comp (X^d) ∣ (X^i) * ((A.comp (X^d)) * (B.comp (X^d)) - W.comp (X^d)) := by
  obtain ⟨Y, hY⟩ := h
  refine ⟨(X^i) * Y.comp (X^d), ?_⟩
  have HH := congrArg (fun P : R[X] => P.comp (X^d)) hY
  simp only [sub_comp, mul_comp] at HH
  rw [HH]
  ring

/-- Exact remainder in one exponent class of a composed monic quotient.
This fixes not only congruence but the canonical degree window for its basis. -/
theorem expanded_remainder [Nontrivial R] (Q A : R[X]) (d i : ℕ)
    (hq : Q.Monic) (hq1 : Q ≠ 1) (hi : i < d) :
    (X^i * expand R d A) %ₘ (expand R d Q) =
      X^i * expand R d (A %ₘ Q) := by
  have hd : 0 < d := by omega
  refine (div_modByMonic_unique (X^i * expand R d (A /ₘ Q)) _ (hq.expand hd) ?_).2
  constructor
  · have h := congrArg (expand R d) (modByMonic_add_div A Q)
    simp only [map_add, map_mul] at h
    rw [← h]
    ring
  · by_cases hz : A %ₘ Q = 0
    · rw [hz, map_zero, mul_zero, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (hq.expand hd).ne_zero)
    · have hl : (A %ₘ Q).natDegree < Q.natDegree := natDegree_modByMonic_lt _ hq hq1
      have hc : expand R d (A %ₘ Q) ≠ 0 := (expand_eq_zero hd).not.2 hz
      have hh : (A %ₘ Q).natDegree*d+i < Q.natDegree*d := by
        calc
          _ < (A %ₘ Q).natDegree*d+d := Nat.add_lt_add_left hi _
          _ = ((A %ₘ Q).natDegree+1)*d := by rw [Nat.add_mul, one_mul]
          _ ≤ _ := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hl)
      apply lt_of_le_of_lt degree_le_natDegree
      rw [natDegree_X_pow_mul i hc, natDegree_expand, degree_eq_natDegree (hq.expand hd).ne_zero,
        natDegree_expand]
      exact_mod_cast hh

/-- After writing an accurate lift as the reference matrix times an
identity perturbation, the determinant ratio is a unit of residue one. -/
theorem determinant_unit_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Ideal R)
    (A B C : Matrix ι ι R) (h : A = B*(1+C))
    (hC : ∀ i j, C i j ∈ I) :
    A.det = B.det * (1+C).det ∧
      Ideal.Quotient.mk I (1+C).det = 1 := by
  constructor
  · rw [h, Matrix.det_mul]
  · rw [RingHom.map_det]
    have hz : C.map (Ideal.Quotient.mk I) = 0 := by
      ext i j
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hC i j)
    simp [Matrix.map_add, hz, Matrix.map_one]

/-- The pure-root block size p^floor(L/2) never exceeds the number
of powers of p in the geometric multiplicity. -/
theorem pure_half_block (L : ℕ) : L / 2 ≤ L - L / 2 := by omega

/-- The generic determinant transfer uses only this scalar comparison:
an entrywise error with precision P becomes a strictly positive-precision
error after using a reference inverse of pole order less than P. -/
theorem inverse_precision (P j : ℕ) (h : j < P) : 0 < P-j := by omega

end Yamamura.Research.MixedRamifiedDescent
