module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Field.ZMod
public import Yamamura.Target
import all Yamamura.Target
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.IntervalCases

/-! A small resultant formula for second-leading-band square-class witnesses. -/

@[expose] public section

namespace Yamamura

open Polynomial
open scoped BigOperators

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


/-- Common denominator for the first 49 harmonic coefficients. -/
def bandDen49 : ℤ := 3099044504245996706400

/-- Integral polynomial obtained by clearing the denominator at degree 49. -/
noncomputable def bandIntegral49 : ℤ[X] :=
  C bandDen49 + ∑ i ∈ Finset.range 49, C (bandDen49 / (i+1 : ℕ)) * X^(i+1)

private local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem bandIntegral49_map :
    bandIntegral49.map (Int.castRingHom (ZMod 19)) =
      (C (6 : ZMod 19) * (X * (X - C (-2)))) ^ 19 := by
  let f := Int.castRingHom (ZMod 19)
  have hsum :
      (∑ i ∈ Finset.range 49, C (f (bandDen49 / (i+1 : ℕ))) * X^(i+1)) =
      ∑ i ∈ ({18,37} : Finset ℕ), C (f (bandDen49 / (i+1 : ℕ))) * X^(i+1) := by
    symm
    apply Finset.sum_subset (by decide)
    intro i hi hnot
    have hlim := Finset.mem_range.mp hi
    have hz : f (bandDen49 / (i+1 : ℕ)) = 0 := by
      interval_cases i <;> first | contradiction | decide
    rw [hz, C_0, zero_mul]
  have h0 : f bandDen49 = 0 := by decide
  have h18 : f (bandDen49 / (18+1 : ℕ)) = 12 := by decide
  have h37 : f (bandDen49 / (37+1 : ℕ)) = 6 := by decide
  unfold bandIntegral49
  simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]
  change C (f bandDen49) + _ = _
  rw [hsum, h0, C_0, zero_add, Finset.sum_insert (by decide), Finset.sum_singleton, h18, h37]
  have hh : C (6 : ZMod 19) * (X * (X - C (-2))) =
      C 12 * X + C 6 * X ^ 2 := by
    rw [show (12 : ZMod 19) = 6 * 2 by decide, C_mul, show C (-2 : ZMod 19) = -C 2 by simp]
    ring
  rw [hh, add_pow_char _ _ 19, mul_pow, mul_pow, ← C_pow, ← C_pow,
    show (12 : ZMod 19)^19 = 12 by decide, show (6 : ZMod 19)^19 = 6 by decide, ← pow_mul]

/-- The modular resultant witness at the hard square degree 49. -/
theorem bandResultant49_mod19 :
    ((bandGeom ℤ 24).resultant bandIntegral49 48 49 : ZMod 19) = 3 := by
  let K := ZMod 19
  let f := Int.castRingHom K
  let G := bandGeom K 24
  let B : K[X] := C 6 * (X * (X - C (-2)))
  have hmap : (bandGeom ℤ 24).map f = G := by simp [G, bandGeom, Polynomial.map_sum]
  have hm : G.natDegree ≤ 48 := (bandGeom_natDegree K 24).le
  have hb : B.leadingCoeff = 6 := by
    rw [show B = C (6 : K) * (X * (X - C (-2))) by rfl, leadingCoeff_mul,
      leadingCoeff_C, leadingCoeff_mul, leadingCoeff_X, leadingCoeff_X_sub_C, one_mul, mul_one]
  have hdeg : B.natDegree = 2 := by
    unfold B
    rw [natDegree_C_mul (by decide : (6 : K) ≠ 0), natDegree_mul]
    · simp
    · exact X_ne_zero
    · exact X_sub_C_ne_zero _
  have hpow : (B^19).natDegree = 38 := by rw [natDegree_pow, hdeg]
  change f ((bandGeom ℤ 24).resultant bandIntegral49 48 49) = _
  rw [← resultant_map_map, hmap, bandIntegral49_map]
  change G.resultant (B^19) 48 (38+11) = _
  rw [resultant_add_right_deg _ _ _ _ _ hpow.le]
  have htop : G.coeff 48 = 1 := by
    unfold G bandGeom
    rw [Finset.sum_range_succ, coeff_add, coeff_X_pow, ite_eq_left rfl, ← lcoeff_apply, map_sum]
    have hz : (∑ i ∈ Finset.range 48, lcoeff K 48 (X^i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have ht := Finset.mem_range.mp hi
      rw [lcoeff_apply, coeff_X_pow, ite_eq_right (by omega)]
    rw [hz, zero_add]
  rw [htop, one_pow, one_mul, ← hpow]
  rw [resultant_pow_right (f:=G) (g:=B) (m:=48) (n:=19) hm (by rw [hb]; decide), hdeg]
  change ((bandGeom K 24).resultant (C (6 : K) * (X * (X-C (-2)))) (2*24) 2)^19 = _
  rw [secondBand_resultant 24 6 (by decide)]
  change ((6 : ZMod 19)^48 * ((2^49+1) / 3))^19 = 3
  have hdiv : ((2 : ZMod 19)^49+1) / 3 = 14 := by
    apply (div_eq_iff (by decide : (3 : ZMod 19) ≠ 0)).mpr
    decide
  rw [hdiv]
  decide

theorem bandResultant49_not_isSquare :
    ¬ IsSquare ((bandGeom ℤ 24).resultant bandIntegral49 48 49) := by
  intro h
  have hh := h.map (Int.castRingHom (ZMod 19))
  change IsSquare (((bandGeom ℤ 24).resultant bandIntegral49 48 49 : ℤ) : ZMod 19) at hh
  rw [bandResultant49_mod19] at hh
  have hn : ¬ ∃ x : ZMod 19, 3 = x*x := by decide
  exact hn hh


theorem bandIntegral49_map_rat :
    bandIntegral49.map (Int.castRingHom ℚ) = C (bandDen49 : ℚ) * truncatedLog 49 := by
  unfold bandIntegral49 truncatedLog
  simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, mul_add, mul_one, Finset.mul_sum]
  apply congrArg (fun q => C (bandDen49 : ℚ) + q)
  apply Finset.sum_congr rfl
  intro i hi
  have hlim := Finset.mem_range.mp hi
  have hc : ((bandDen49 / (i+1 : ℕ) : ℤ) : ℚ) =
      (bandDen49 : ℚ) * ((1 : ℚ) / (i+1 : ℕ)) := by
    interval_cases i <;> norm_num [bandDen49]
  rw [← mul_assoc, ← C_mul, ← hc]
  rfl

/-- The mod-19 certificate gives a nonsquare discriminant once the degree,
leading coefficient and derivative identities are supplied. -/
theorem truncatedLog49_discr_not_isSquare
    (hd : (truncatedLog 49).natDegree = 49)
    (hl : (truncatedLog 49).leadingCoeff = 1/49)
    (hder : (truncatedLog 49).derivative = bandGeom ℚ 24) :
    ¬ IsSquare (truncatedLog 49).discr := by
  let A := truncatedLog 49
  have hp : 0 < A.degree := natDegree_pos_iff_degree_pos.mp (by simp [A, hd])
  have hres : (bandGeom ℚ 24).resultant A 48 49 = (1/49 : ℚ) * A.discr := by
    have hv := resultant_deriv hp
    change A.natDegree = 49 at hd
    change A.leadingCoeff = (1/49 : ℚ) at hl
    change A.derivative = bandGeom ℚ 24 at hder
    rw [hd, hl, hder] at hv
    have hflip := resultant_comm (bandGeom ℚ 24) A 48 49
    norm_num at hv hflip
    rw [hflip, hv]
  have hm : (bandGeom ℤ 24).map (Int.castRingHom ℚ) = bandGeom ℚ 24 := by
    simp [bandGeom, Polynomial.map_sum]
  have hscaled :
      (((bandGeom ℤ 24).resultant bandIntegral49 48 49 : ℤ) : ℚ) =
        (bandDen49 : ℚ) ^ 48 * ((1/49 : ℚ) * A.discr) := by
    change Int.castRingHom ℚ ((bandGeom ℤ 24).resultant bandIntegral49 48 49) = _
    rw [← resultant_map_map, hm, bandIntegral49_map_rat, resultant_C_mul_right, hres]
  rintro ⟨r,hr⟩
  change A.discr = r*r at hr
  apply bandResultant49_not_isSquare
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(bandDen49 : ℚ)^24 * r / 7, ?_⟩
  rw [hscaled, hr]
  ring

end Yamamura
