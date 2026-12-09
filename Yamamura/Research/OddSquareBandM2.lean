module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Field.ZMod
public import Yamamura.Target
import all Yamamura.Target
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Band `m = 2` resultant congruence

This module proves the finite-field resultant evaluation used by
`research/strategies/odd-square-density-one.md`.  The proof uses the
characteristic-`p` factorization of the second-band polynomial.
-/

namespace Yamamura.Research.OddSquareBandM2

open Polynomial
open scoped BigOperators

/-- The derivative polynomial `G_n(X) = 1 + X + ⋯ + X^{n-1}` over `ZMod p`. -/
noncomputable def geomPoly (p n : ℕ) : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range n, X ^ j

/-- Length-`2*m+1` geometric polynomial used in odd-degree discriminants. -/
noncomputable def bandGeom (K : Type*) [CommRing K] (m : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (2*m+1), X ^ i

theorem bandGeom_natDegree (K : Type*) [CommRing K] [Nontrivial K] (m : ℕ) :
    (bandGeom K m).natDegree = 2*m := by
  suffices h : ∀ d : ℕ, (∑ i ∈ Finset.range (d+1), (X : K[X]) ^ i).natDegree = d by
    exact h (2*m)
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · rw [ih, natDegree_X_pow]
      omega

/-- The norm of the two-term second-band polynomial, with its scaling kept explicit. -/
theorem secondBand_resultant {K : Type*} [Field K] (m : ℕ) (c : K)
    (hthree : (3 : K) ≠ 0) :
    (bandGeom K m).resultant (C c * (X * (X - C (-2)))) (2*m) 2 =
      c ^ (2*m) * ((2 ^ (2*m+1) + 1) / 3) := by
  let G := bandGeom K m
  have hG : G.natDegree ≤ 2*m := (bandGeom_natDegree K m).le
  have h₀ : G.eval 0 = 1 := by simp [G, bandGeom, geom_sum_succ]
  have h₂ : G.eval (-2) = (2 ^ (2*m+1) + 1) / 3 := by
    rw [eq_div_iff hthree]
    have h := geom_sum_mul (-2 : K) (2*m+1)
    have hp : (-2 : K) ^ (2*m+1) = -(2 ^ (2*m+1)) := by
      rw [neg_pow, pow_succ (-1 : K), pow_mul (-1 : K) 2 m]
      simp
    rw [hp] at h
    have he : G.eval (-2) = ∑ i ∈ Finset.range (2*m+1), (-2 : K)^i := by
      simp [G, bandGeom]
    rw [he]
    linear_combination -h
  change G.resultant _ _ _ = _
  rw [resultant_C_mul_right]
  have hd : (X - C (-2 : K)).natDegree = 1 := natDegree_X_sub_C _
  have hmul : G.resultant (X * (X - C (-2))) (2*m) 2 =
      G.resultant X (2*m) 1 * G.resultant (X - C (-2)) (2*m) 1 := by
    let T : K[X] := X - C (-2)
    have h := resultant_mul_right G (X : K[X]) T (2*m) hG
    have hT : T.natDegree = 1 := hd
    rw [natDegree_X, hT] at h
    exact h
  rw [hmul]
  have hx : G.resultant X (2*m) 1 = 1 := by
    have h := resultant_X_pow_right G (2*m) 1 hG
    rw [pow_one, pow_one, coeff_zero_eq_eval_zero, h₀] at h
    simpa [pow_mul] using h
  have hy : G.resultant (X - C (-2)) (2*m) 1 = G.eval (-2) := by
    have h := resultant_X_sub_C_pow_right G (-2) (2*m) 1 hG
    rw [pow_one, pow_one] at h
    simpa [pow_mul] using h
  rw [hx, hy, one_mul, h₂]

/--
Lemma 1 of `research/strategies/odd-square-density-one.md`: for an odd prime
`p ≥ 5` and `2 * p^e ≤ n < 3 * p^e`, the mod-`p` second-band resultant is
`(2^n + 1) / (3 * 2^(n - 1))` in `ZMod p`.
-/
theorem band_m2_resultant_mod_p_candidate
    (p n e : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hn4 : n % 4 = 1) (hndiv : ¬ p ∣ n)
    (hlo : 2 * p ^ e ≤ n) (hhi : n < 3 * p ^ e) :
    (geomPoly p n).resultant (X ^ (p ^ e) + C ((2 : ZMod p)⁻¹) * X ^ (2 * p ^ e)) =
      ((2 : ZMod p) ^ n + 1) * ((3 : ZMod p) * (2 : ZMod p) ^ (n - 1))⁻¹ := by
  let K := ZMod p
  let q := p ^ e
  have hp : p.Prime := Fact.out
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2*m + 1 := by
    use (n - 1) / 2
    omega
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3 : (3 : K) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  let c : K := (2 : K)⁻¹
  let B : K[X] := C c * (X * (X - C (-2)))
  have hc2 : (2 : K) * c = 1 := mul_inv_cancel₀ h2
  have hc : c ≠ 0 := inv_ne_zero h2
  have hfactor : C c * (X * (X - C (-2))) = C (2*c) * X + C c * X^2 := by
    rw [C_mul, show C (-2 : K) = -C 2 by simp]
    ring
  have hfactorX : B = X + C c * X^2 := by
    rw [show B = C c * (X * (X - C (-2))) by rfl, hfactor, hc2, C_1, one_mul]
  have hpow : B^q = X^q + C c * X^(2*q) := by
    rw [hfactorX]
    change (X + C c * X^2)^(p^e) = _
    rw [add_pow_char_pow _ _ p e, mul_pow, ← C_pow, ZMod.pow_card_pow, ← pow_mul]
  have hGdeg : (geomPoly p (2*m+1)).natDegree = 2*m :=
    bandGeom_natDegree K m
  have hb : B.leadingCoeff = c := by
    rw [show B = C c * (X * (X - C (-2))) by rfl, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_mul, leadingCoeff_X, leadingCoeff_X_sub_C, one_mul, mul_one]
  have hdeg : B.natDegree = 2 := by
    rw [show B = C c * (X * (X - C (-2))) by rfl, natDegree_C_mul hc,
      natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X, natDegree_X_sub_C]
  have hpowdeg : (B^q).natDegree = 2*q := by rw [natDegree_pow, hdeg, mul_comm]
  change (geomPoly p (2*m+1)).resultant (X^q + C c * X^(2*q)) = _
  rw [← hpow, hGdeg, hpowdeg]
  have hG : (geomPoly p (2*m+1)).natDegree ≤ 2*m := hGdeg.le
  have hup : (geomPoly p (2*m+1)).resultant (B^q) (2*m) (2*q) =
      ((geomPoly p (2*m+1)).resultant B (2*m) B.natDegree)^q := by
    simpa only [hpowdeg] using resultant_pow_right (f := geomPoly p (2*m+1)) (g := B)
      (m := 2*m) (n := q) hG (by rw [hb]; exact pow_ne_zero _ hc)
  rw [hup, hdeg]
  change ((bandGeom K m).resultant (C c * (X * (X - C (-2)))) (2*m) 2)^q = _
  rw [secondBand_resultant m c h3, ZMod.pow_card_pow]
  have hm1 : 2*m + 1 - 1 = 2*m := by omega
  rw [hm1]
  field_simp [h2, h3]
  have hcpow : c^(m*2) * (2 : K)^(m*2) = 1 := by
    rw [← mul_pow, mul_comm c 2, hc2, one_pow]
  linear_combination (1 + (2 : K)^(m*2) * 2) * hcpow

end Yamamura.Research.OddSquareBandM2
