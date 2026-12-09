module

public import Yamamura.Target
import all Yamamura.Target
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.List.GetD

public noncomputable section

open Polynomial
namespace Yamamura.Research.PadicModel

private theorem prime_coprime_below (p : ℕ) [Fact (Nat.Prime p)]
    {i : ℕ} (hi : 0 < i) (hip : i < p) : p.Coprime i :=
  (Fact.out (p := Nat.Prime p)).coprime_iff_not_dvd.mpr <|
    fun h => (not_le_of_gt hip) (Nat.le_of_dvd hi h)

private theorem natCast_isUnit (p i : ℕ) [Fact (Nat.Prime p)]
    (h : p.Coprime i) : IsUnit (i : ℤ_[p]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr h)

/-- The inverse of the indicated natural in the p-adic integer ring,
or zero when the natural is not a unit. -/
def integralInverse (p : ℕ) [Fact (Nat.Prime p)] (i : ℕ) : ℤ_[p] :=
  if h : p.Coprime i then ((natCast_isUnit p i h).unit⁻¹ : (ℤ_[p])ˣ) else 0

theorem integralInverse_mul (p i : ℕ) [Fact (Nat.Prime p)] (h : p.Coprime i) :
    integralInverse p i * (i : ℤ_[p]) = 1 := by
  let u := (natCast_isUnit p i h).unit
  have hu : (u : ℤ_[p]) = (i : ℤ_[p]) := (natCast_isUnit p i h).unit_spec
  rw [integralInverse, dite_eq_left h]
  change (↑u⁻¹ : ℤ_[p]) * (i : ℤ_[p]) = 1
  rw [← hu]
  exact u.inv_mul

theorem map_integralInverse (p i : ℕ) [Fact (Nat.Prime p)]
    {L : Type*} [Field L] (φ : ℤ_[p] →+* L) (h : p.Coprime i) :
    φ (integralInverse p i) = (i : L)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa only [map_mul, map_natCast, map_one] using congrArg φ (integralInverse_mul p i h)

/-- An integral model with exactly the rational truncated log coefficients
when the prime exceeds the degree. -/
def raw (p n : ℕ) [Fact (Nat.Prime p)] : ℤ_[p][X] :=
  ofCoeffList (1 :: (List.range' 1 n).map (integralInverse p))

theorem raw_map (p n : ℕ) [Fact (Nat.Prime p)] (hn : n < p)
    {L : Type*} [Field L] (φ : ℤ_[p] →+* L) :
    (raw p n).map φ = ofCoeffList (1 :: (List.range' 1 n).map (fun i : ℕ => (i : L)⁻¹)) := by
  rw [raw, map_ofCoeffList, List.map_cons, map_one, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range'.mp hi
  exact map_integralInverse p i φ (prime_coprime_below p (by omega) (by omega))

theorem ofCoeffList_range' {R : Type*} [Semiring R] (f : ℕ → R) (a n : ℕ) :
    ofCoeffList ((List.range' a n).map f) =
      ∑ k ∈ Finset.range n, C (f (a+k)) * X^k := by
  induction n generalizing a with
  | zero => simp [ofCoeffList_nil]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, ofCoeffList_cons, ih, Finset.sum_range_succ',
      Finset.mul_sum]
    simp only [add_zero, pow_zero, mul_one]
    rw [add_comm (C (f a))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ', ← mul_assoc, X_mul_C, mul_assoc]
    congr 3; omega

theorem ofCoeffList_inv_range (L : Type*) [Field L] (n : ℕ) :
    ofCoeffList (1 :: (List.range' 1 n).map (fun i : ℕ => (i : L)⁻¹)) =
      1 + ∑ k ∈ Finset.range n, C (((k+1 : ℕ) : L)⁻¹) * X^(k+1) := by
  rw [ofCoeffList_cons, ofCoeffList_range', map_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ', ← mul_assoc, X_mul_C, mul_assoc, Nat.add_comm 1 i]

theorem raw_maps_truncatedLog (p n : ℕ) [Fact (Nat.Prime p)] (hn : n < p) :
    (raw p n).map (algebraMap ℤ_[p] ℚ_[p]) =
      (truncatedLog n).map (algebraMap ℚ ℚ_[p]) := by
  rw [raw_map p n hn, ofCoeffList_inv_range, truncatedLog]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul,
    map_C, Polynomial.map_pow, map_X, one_div, map_inv₀, map_natCast]

private theorem raw_coeff_last (p n : ℕ) [Fact (Nat.Prime p)] (hn : 0 < n) :
    (raw p n).coeff n = integralInverse p n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [raw, coeff_ofCoeffList, List.getD_cons_succ]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range' (Nat.lt_succ_self n), Option.map_some, Option.getD_some,
      Nat.one_mul, Nat.add_comm 1 n]

theorem raw_natDegree (p n : ℕ) [Fact (Nat.Prime p)] (hn : 0 < n) (hnp : n < p) :
    (raw p n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [raw, coeff_ofCoeffList, List.getD_eq_default]
    simp
    omega
  · rw [raw_coeff_last p n hn]
    intro h
    have he := integralInverse_mul p n (prime_coprime_below p hn hnp)
    rw [h, zero_mul] at he
    exact zero_ne_one he

/-- Multiplication by the degree normalizes the leading coefficient to one.
Because the degree is nonzero and less than p, this is unit scaling. -/
def monicModel (p n : ℕ) [Fact (Nat.Prime p)] : ℤ_[p][X] :=
  C (n : ℤ_[p]) * raw p n

theorem monicModel_monic (p n : ℕ) [Fact (Nat.Prime p)] (hn : 0 < n) (hnp : n < p) :
    (monicModel p n).Monic := by
  rw [Monic, monicModel, leadingCoeff_C_mul_of_isUnit
      (natCast_isUnit p n (prime_coprime_below p hn hnp)), leadingCoeff, raw_natDegree p n hn hnp,
    raw_coeff_last p n hn, mul_comm]
  exact integralInverse_mul p n (prime_coprime_below p hn hnp)

theorem monicModel_maps_truncatedLog (p n : ℕ) [Fact (Nat.Prime p)] (hn : n < p) :
    (monicModel p n).map (algebraMap ℤ_[p] ℚ_[p]) =
      C (n : ℚ_[p]) * (truncatedLog n).map (algebraMap ℚ ℚ_[p]) := by
  rw [monicModel, Polynomial.map_mul, map_C, map_natCast, raw_maps_truncatedLog p n hn]

theorem monicModel_map_field (p n : ℕ) [Fact (Nat.Prime p)] (hn : n < p)
    {L : Type*} [Field L] (φ : ℤ_[p] →+* L) :
    (monicModel p n).map φ =
      C (n : L) * ofCoeffList (1 :: (List.range' 1 n).map (fun i : ℕ => (i : L)⁻¹)) := by
  rw [monicModel, Polynomial.map_mul, map_C, map_natCast, raw_map p n hn]

theorem monicModel_toZMod (p n : ℕ) [Fact (Nat.Prime p)] (hn : n < p) :
    (monicModel p n).map PadicInt.toZMod =
      C (n : ZMod p) *
        ofCoeffList (1 :: (List.range' 1 n).map (fun i : ℕ => (i : ZMod p)⁻¹)) :=
  monicModel_map_field p n hn PadicInt.toZMod

end Yamamura.Research.PadicModel
