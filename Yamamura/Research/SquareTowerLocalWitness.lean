module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-! Formal kernel of the compressed local-resultant and residue obstruction used by square towers. -/

@[expose] public section

namespace Yamamura

open Polynomial
open scoped BigOperators

/-- The geometric polynomial `1 + X + ⋯ + X^(n-1)`. -/
noncomputable def geomPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range n, X ^ i

theorem geomPoly_mul_X_sub_one (R : Type*) [CommRing R] (n : ℕ) :
    geomPoly R n * (X - 1) = X ^ n - 1 := by
  simp [geomPoly, geom_sum_mul]

/-- In characteristic `p`, extracting the `p`-power part of a degree factors the
geometric polynomial into the `(X - 1)`-power and the prime-to-`p` part. -/
theorem geomPoly_factorization (F : Type*) [Field F] {p n a d : ℕ} [ExpChar F p]
    (hn : n = p ^ a * d) :
    geomPoly F n =
      (X - 1) ^ (p ^ a - 1) * geomPoly F d ^ p ^ a := by
  have ht : 0 < p ^ a := expChar_pow_pos F p a
  apply mul_right_cancel₀ (b := (X - 1 : F[X])) (by simpa using X_sub_C_ne_zero (1 : F))
  calc
    geomPoly F n * (X - 1) = X ^ n - 1 := geomPoly_mul_X_sub_one F n
    _ = X ^ (p ^ a * d) - 1 := by rw [hn]
    _ = (X ^ d) ^ p ^ a - 1 ^ p ^ a := by rw [mul_comm (p ^ a) d, pow_mul, one_pow]
    _ = (X ^ d - 1) ^ p ^ a := by rw [sub_pow_expChar_pow]
    _ = ((X - 1) * geomPoly F d) ^ p ^ a := by
      congr 1
      rw [show (X - 1 : F[X]) * geomPoly F d = geomPoly F d * (X - 1) from mul_comm _ _,
        geomPoly_mul_X_sub_one]
    _ = (X - 1) ^ p ^ a * geomPoly F d ^ p ^ a := by rw [mul_pow]
    _ = ((X - 1) ^ (p ^ a - 1) * geomPoly F d ^ p ^ a) * (X - 1) := by
      have hx : (X - 1 : F[X]) ^ p ^ a = (X - 1) ^ (p ^ a - 1) * (X - 1) := by
        calc
          (X - 1 : F[X]) ^ p ^ a = (X - 1) ^ ((p ^ a - 1) + 1) := by
            rw [Nat.sub_add_cancel ht]
          _ = (X - 1) * (X - 1) ^ (p ^ a - 1) := pow_succ' _ _
          _ = (X - 1) ^ (p ^ a - 1) * (X - 1) := mul_comm _ _
      rw [hx]
      ac_rfl

/-- The Frobenius factorization compresses a geometric-polynomial resultant.
This is the finite-field form of the resultant identity used by the local
witness test. -/
theorem geomPoly_resultant_frobenius (F : Type*) [Field F] {p a d q : ℕ} [ExpChar F p]
    (hd : 0 < d) (H : F[X]) (hH : H ≠ 0) :
    (geomPoly F (p ^ a * d)).resultant (H ^ q) =
      (eval 1 H) ^ ((p ^ a - 1) * q) *
        ((geomPoly F d).resultant H) ^ (p ^ a * q) := by
  have hGne : geomPoly F d ≠ 0 := by
    have hm : (geomPoly F d).Monic := by
      simpa [geomPoly] using monic_geom_sum_X (R := F) hd.ne'
    exact hm.ne_zero
  have hXne : (X - 1 : F[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : F)
  have hXpow : (X - 1 : F[X]) ^ (p ^ a - 1) ≠ 0 := pow_ne_zero _ hXne
  have hGpow : geomPoly F d ^ p ^ a ≠ 0 := pow_ne_zero _ hGne
  rw [geomPoly_factorization F (n := p ^ a * d) rfl]
  rw [natDegree_mul hXpow hGpow]
  rw [resultant_mul_left ((X - 1 : F[X]) ^ (p ^ a - 1)) (geomPoly F d ^ p ^ a)
    (H ^ q) ((H ^ q).natDegree) le_rfl]
  have hXdeg : ((X - 1 : F[X]) ^ (p ^ a - 1)).natDegree = p ^ a - 1 := by
    change ((X - C (1 : F) : F[X]) ^ (p ^ a - 1)).natDegree = p ^ a - 1
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hxc : (X - 1 : F[X]) = X - C (1 : F) := rfl
  rw [hXdeg, hxc,
    resultant_X_sub_C_pow_left (1 : F) (H ^ q) (p ^ a - 1) ((H ^ q).natDegree) le_rfl]
  rw [resultant_pow_right _ _ _ _ le_rfl (pow_ne_zero q (leadingCoeff_ne_zero.mpr hH))]
  rw [resultant_pow_left _ _ _ _ (pow_ne_zero (p ^ a) (leadingCoeff_ne_zero.mpr hGne)) le_rfl]
  simp only [eval_pow]
  rw [← pow_mul, ← pow_mul, mul_comm q (p ^ a - 1)]

/-- Odd `p`-adic valuation is a certified rational nonsquare obstruction. -/
theorem not_isSquare_rat_of_odd_padicValRat {p : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : Odd (padicValRat p x)) : ¬ IsSquare x := by
  intro hs
  exact Int.not_even_iff_odd.mpr hx ((Rat.isSquare_iff_even_factorization.mp hs).2 p hp)

/-- If the image of an integer in a ring is nonsquare, the integer is not a
rational square.  In applications the ring is a residue field, where this is
the unit quadratic-character obstruction. -/
theorem not_isSquare_intCast_of_image_notSquare (R : Type*) [Ring R] (z : ℤ)
    (hz : ¬ IsSquare (z : R)) : ¬ IsSquare (z : ℚ) := by
  intro hs
  obtain ⟨y, hy⟩ := Rat.isSquare_intCast_iff.mp hs
  apply hz
  use (y : R)
  rw [← Int.cast_mul, ← hy]

end Yamamura
