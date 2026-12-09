module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum

/-! The exact leading-band residue is stable under prime-power inflation
when the harmonic polynomial does not vanish at 1. -/

public noncomputable section

open Polynomial

namespace Yamamura.Research.PrimePowerInflation

/-- The derivative geometric polynomial of the truncated logarithm. -/
def geom (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range n, X ^ i

theorem geom_monic {R : Type*} [CommSemiring R] {n : ℕ} (hn : n ≠ 0) :
    (geom R n).Monic := monic_geom_sum_X hn

theorem geom_mul_sub_one {R : Type*} [CommRing R] (n : ℕ) :
    geom R n * (X - 1) = (X : R[X]) ^ n - 1 := by
  exact geom_sum_mul _ n

/-- The additional factor of (X-1) is genuine in characteristic p. -/
theorem geom_inflate {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} [Fact (Nat.Prime p)] [CharP R p] (n r : ℕ) :
    geom R (n * p^r) = ((X : R[X]) - 1)^(p^r - 1) * (geom R n)^(p^r) := by
  have hp : 0 < p^r := Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos
  have hX : ((X : R[X]) - 1) ≠ 0 := by simpa only [C_1] using (X_sub_C_ne_zero (1 : R))
  apply mul_right_cancel₀ hX
  rw [geom_mul_sub_one]
  calc
    _ = ((X : R[X]) ^ n - 1)^(p^r) := by rw [sub_pow_char_pow, ← pow_mul, one_pow]
    _ = (geom R n * (X - 1))^(p^r) := by rw [geom_mul_sub_one]
    _ = _ := by
      rw [mul_pow, mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p^r)]
      exact mul_comm _ _

/-- The exact resultant identity, with the sign left explicit. -/
theorem resultant_geom_inflate {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} [Fact (Nat.Prime p)] [CharP R p] {n : ℕ} (hn : n ≠ 0)
    (r : ℕ) (h : R[X]) :
    h.resultant (geom R (n*p^r)) =
      ((-1 : R)^(h.natDegree * (p^r - 1)) * (h.eval 1)^(p^r - 1)) *
        (h.resultant (geom R n))^(p^r) := by
  have hx : (X - C (1 : R))^(p^r - 1) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have hy : (geom R n)^(p^r) ≠ 0 := pow_ne_zero _ (geom_monic hn).ne_zero
  have hleft : h.resultant ((X - C (1 : R))^(p^r-1)) =
      (-1 : R)^(h.natDegree * (p^r - 1)) * h.eval 1 ^ (p^r - 1) := by
    simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using
      resultant_X_sub_C_pow_right h 1 h.natDegree (p^r-1) le_rfl
  have hright : h.resultant ((geom R n)^(p^r)) =
      (h.resultant (geom R n))^(p^r) :=
    resultant_pow_right h (geom R n) h.natDegree (p^r) le_rfl
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr (geom_monic (R := R) hn).ne_zero))
  rw [geom_inflate (p := p), ← C_1, natDegree_mul' (mul_ne_zero
      (leadingCoeff_ne_zero.mpr hx) (leadingCoeff_ne_zero.mpr hy)),
    resultant_mul_right _ _ _ _ le_rfl]
  exact congrArg₂ (· * ·) hleft hright

private theorem even_pred_prime_pow {p : ℕ} (hp : Odd p) (r : ℕ) :
    Even (p^r - 1) := by
  obtain ⟨k,hk⟩ := (hp.pow : Odd (p^r))
  exact ⟨k, by omega⟩

/-- Over the prime field the resultant is unchanged, not merely equal
as a square class, whenever the auxiliary factor does not vanish at 1. -/
theorem zmod_resultant_inflation_stable {p n : ℕ} [Fact (Nat.Prime p)]
    (hp : Odd p) (hn : n ≠ 0) (r : ℕ) (h : (ZMod p)[X]) (h1 : h.eval 1 ≠ 0) :
    h.resultant (geom (ZMod p) (n*p^r)) = h.resultant (geom (ZMod p) n) := by
  have hq : 0 < p^r := Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos
  have hv : h.eval 1 ^ (p^r - 1) = 1 := by
    have he := ZMod.pow_card_pow (n := r) (h.eval 1)
    apply mul_right_cancel₀ h1
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p^r), he, one_mul]
  rw [resultant_geom_inflate hn, ((even_pred_prime_pow hp r).mul_left h.natDegree).neg_one_pow,
    hv, ZMod.pow_card_pow, one_mul, one_mul]

/-- If the auxiliary factor vanishes at 1, inflation by a positive
prime power instead produces a zero resultant, regardless of the old residue. -/
theorem zmod_resultant_inflation_singular {p n r : ℕ} [Fact (Nat.Prime p)]
    (hn : n ≠ 0) (hr : 0 < r) (h : (ZMod p)[X]) (h1 : h.eval 1 = 0) :
    h.resultant (geom (ZMod p) (n*p^r)) = 0 := by
  have hq : 1 < p^r := one_lt_pow₀ (Fact.out (p := Nat.Prime p)).one_lt hr.ne'
  rw [resultant_geom_inflate hn, h1, zero_pow (by omega : p^r - 1 ≠ 0), mul_zero, zero_mul]

end Yamamura.Research.PrimePowerInflation
