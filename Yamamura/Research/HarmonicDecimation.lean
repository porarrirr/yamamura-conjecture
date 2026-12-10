module

public import Mathlib.RingTheory.PowerBasis
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.BigOperators.Field

public section

set_option autoImplicit false

namespace Yamamura.Research.HarmonicDecimation

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- The zeroth coordinate in the power basis is supported precisely on powers
whose exponents are divisible by the dimension. -/
theorem powerBasis_coord_zero_pow (B : PowerBasis K E) (ht : 0 < B.dim)
    (u : K) (hu : B.gen ^ B.dim = algebraMap K E u) (k : ℕ) :
    B.basis.coord ⟨0, ht⟩ (B.gen ^ k) =
      if B.dim ∣ k then u ^ (k / B.dim) else 0 := by
  let i : Fin B.dim := ⟨k % B.dim, Nat.mod_lt k ht⟩
  have hpower : B.gen ^ k = (u ^ (k / B.dim)) • B.basis i := by
    rw [Algebra.smul_def, map_pow, ← hu, ← pow_mul, PowerBasis.coe_basis, ← pow_add]
    exact congrArg (B.gen ^ ·) (Nat.div_add_mod k B.dim).symm
  rw [hpower, map_smul, Module.Basis.coord_apply]
  rw [Module.Basis.repr_self]
  by_cases hd : B.dim ∣ k
  · have hi : i = ⟨0, ht⟩ := Fin.ext (Nat.mod_eq_zero_of_dvd hd)
    simp [hd, hi]
  · have hi : i ≠ ⟨0, ht⟩ := fun H ↦ hd (Nat.dvd_of_mod_eq_zero (congrArg Fin.val H))
    simp [hd, hi]

/-- Use positive indices so the constant coefficient is kept separately. -/
noncomputable def value (F : Type*) [Field F] (n : ℕ) (x c : F) : F :=
  c + ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : F)

private theorem sum_multiples {t m : ℕ} (ht : 0 < t) (f : ℕ → K) :
    (∑ k ∈ Finset.Icc 1 (t*m), if t ∣ k then f (k/t) else 0) =
      ∑ j ∈ Finset.Icc 1 m, f j := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun j _ ↦ t*j)
  · intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ht hj1, Nat.mul_le_mul_left _ hjm⟩, dvd_mul_right _ _⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left ht hij
  · intro k hk
    obtain ⟨hm, j, hj⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk0, hkm⟩ := Finset.mem_Icc.mp hm
    subst k
    refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra H
      have : j = 0 := by omega
      simp [this] at hk0
    · exact Nat.le_of_mul_le_mul_left hkm ht
  · intro j _
    rw [Nat.mul_div_cancel_left _ ht]

/-- Exact decimation: the zero coordinate of the actual logarithmic sum in a
power basis of length t is the shorter sum of length m with constant t,
divided by t. This holds over any field in which t is a unit. -/
theorem coord_zero_log (B : PowerBasis K E) (ht : 0 < B.dim)
    (htK : (B.dim : K) ≠ 0) (u : K) (hu : B.gen ^ B.dim = algebraMap K E u) (m : ℕ) :
    B.basis.coord ⟨0, ht⟩ (value E (B.dim*m) B.gen 1) =
      value K m u (B.dim : K) / (B.dim : K) := by
  let L := B.basis.coord ⟨0, ht⟩
  have hOne : L 1 = 1 := by
    simpa only [pow_zero, Nat.zero_div, pow_zero, ite_eq_left (dvd_zero _)] using
      powerBasis_coord_zero_pow B ht u hu 0
  have hTerm (k : ℕ) : L (B.gen ^ k / (k : E)) =
      if B.dim ∣ k then (u ^ (k / B.dim) / ((k / B.dim : ℕ) : K)) / (B.dim : K)
      else 0 := by
    have H : B.gen ^ k / (k : E) = ((k : K)⁻¹) • B.gen ^ k := by
      rw [Algebra.smul_def, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm]
    rw [H, map_smul]
    change (k : K)⁻¹ * B.basis.coord ⟨0, ht⟩ (B.gen ^ k) = _
    rw [powerBasis_coord_zero_pow B ht u hu]
    split
    · rename_i hd
      have h : B.dim * (k / B.dim) = k := Nat.mul_div_cancel' hd
      nth_rw 1 [← h]
      push_cast
      simp only [mul_inv_rev, div_eq_mul_inv]
      ac_rfl
    · rw [mul_zero]
  change L (_ + _) = (_ + _) / _
  rw [map_add, map_sum, hOne, add_div, div_self htK, Finset.sum_div]
  congr 1
  simpa only [hTerm] using (sum_multiples ht
    (fun j ↦ (u ^ j / (j : K)) / (B.dim : K)))

/-- A vanishing actual logarithmic value forces the lower-degree shifted
value to vanish. Existence of the indicated power basis is a separate input. -/
theorem shorter_value_zero (B : PowerBasis K E) (ht : 0 < B.dim)
    (htK : (B.dim : K) ≠ 0) (u : K) (hu : B.gen ^ B.dim = algebraMap K E u) (m : ℕ)
    (hzero : value E (B.dim*m) B.gen 1 = 0) :
    value K m u (B.dim : K) = 0 := by
  have h := coord_zero_log B ht htK u hu m
  rw [hzero, map_zero] at h
  exact (div_eq_zero_iff.mp h.symm).resolve_right htK

open Polynomial

/-- If u has the full ℓ-primary order available in a finite field, then
X^(ℓ^b)-u is irreducible for every b. The order hypotheses are stated
directly so no characteristic-specific notation enters the decimation law. -/
theorem prime_power_binomial_irreducible [Fintype K] {ell b : ℕ}
    (hprime : ell.Prime) (hodd : ell ≠ 2) (u : K) (hu : u ≠ 0)
    (hd : ell ∣ Fintype.card K - 1)
    (horder : ¬ orderOf u ∣ (Fintype.card K - 1) / ell) :
    Irreducible (X ^ (ell^b) - C u) := by
  apply irreducible_X_pow_sub_C_of_prime_pow_of_ne_two hprime hodd b
  intro y hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hu (hy.symm.trans (zero_pow hprime.ne_zero))
  apply horder
  apply orderOf_dvd_of_pow_eq_one
  rw [← hy, ← pow_mul, Nat.mul_div_cancel' hd]
  exact FiniteField.pow_card_sub_one_eq_one y hy0

/-- The binomial quotient has the required power basis as soon as it is
irreducible. A vanishing degree-(tm) harmonic value at its root therefore
forces the degree-m decimation to vanish in the base field. -/
theorem shorter_value_zero_adjoinRoot {u : K} {t m : ℕ}
    (ht : 0 < t) (htK : (t : K) ≠ 0)
    [hirr : Fact (Irreducible (X^t - C u))]
    (hz : value (AdjoinRoot (X^t - C u)) (t*m) (AdjoinRoot.root (X^t - C u)) 1 = 0) :
    value K m u (t : K) = 0 := by
  let f : K[X] := X^t - C u
  let B : PowerBasis K (AdjoinRoot f) := AdjoinRoot.powerBasis hirr.out.ne_zero
  have hd : B.dim = t := by
    change (X^t - C u).natDegree = t
    exact natDegree_X_pow_sub_C (R := K) (a := u)
  have hroot : B.gen ^ B.dim = algebraMap K (AdjoinRoot f) u := by
    rw [hd]
    have h : aeval (AdjoinRoot.root f) f = 0 :=
      (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    apply sub_eq_zero.mp
    simpa [B, f, aeval_def] using h
  have ht' : 0 < B.dim := by simpa [hd] using ht
  have htk' : (B.dim : K) ≠ 0 := by simpa [hd] using htK
  have hz' : value (AdjoinRoot f) (B.dim*m) B.gen 1 = 0 := by
    simpa [B, hd, f] using hz
  have h := shorter_value_zero B ht' htk' u hroot m hz'
  simpa [hd] using h

/-- The same decimation holds for each root of the irreducible binomial
in any extension, not only the distinguished quotient root. -/
theorem shorter_value_zero_of_root {u : K} {z : E} {t m : ℕ}
    (ht : 0 < t) (htK : (t : K) ≠ 0)
    (hirr : Irreducible (X^t - C u))
    (hzpow : z ^ t = algebraMap K E u)
    (hz : value E (t*m) z 1 = 0) : value K m u (t : K) = 0 := by
  let f : K[X] := X^t - C u
  let _ : Fact (Irreducible f) := ⟨hirr⟩
  have h : f.eval₂ (algebraMap K E) z = 0 := by
    simp [f, hzpow]
  let g : AdjoinRoot f →ₐ[K] E := AdjoinRoot.liftAlgHom f (Algebra.ofId K E) z h
  apply shorter_value_zero_adjoinRoot (m := m) ht htK
  change value (AdjoinRoot f) (t*m) (AdjoinRoot.root f) 1 = 0
  apply g.injective
  have hg : g (AdjoinRoot.root f) = z := AdjoinRoot.liftAlgHom_root f (Algebra.ofId K E) z h
  have hgr : g.toRingHom (AdjoinRoot.root f) = z := hg
  simpa only [value, map_add, map_one, map_sum, map_div₀, map_pow, map_natCast, hg, hgr, map_zero]
    using hz

/-- Determinant of multiplication by A+B*x+C*x² in the cubic
algebra x³=y, in basis (1,x,x²). -/
theorem cubic_relative_norm {R : Type*} [CommRing R] (A B C y : R) :
    Matrix.det !![A, y*C, y*B; B, A, y*C; C, B, A] =
      A^3 + y*B^3 + y^2*C^3 - 3*y*A*B*C := by
  rw [Matrix.det_fin_three]
  simp
  ring

end Yamamura.Research.HarmonicDecimation
