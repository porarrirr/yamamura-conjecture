module

public import Yamamura.Research.SimultaneousFirstBand
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Odd-place square lifting, including the actual cleared critical resultant. -/

namespace Yamamura.Research.SimultaneousFirstBand

open Polynomial Finset

private theorem norm_lt_one_of_residue_zero {p : ℕ} [Fact p.Prime]
    {u : ℤ_[p]} (h : PadicInt.toZMod u = 0) : ‖u‖ < 1 := by
  have hk : u ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hk
  exact (PadicInt.norm_lt_one_iff_dvd _).2 hk

/-- A nonzero square residue at an odd prime lifts to an actual p-adic
integer square, by Hensel at a natural representative of the root. -/
public theorem square_of_nonzero_square_residue {p : ℕ} [Fact p.Prime]
    (h2 : (2 : ZMod p) ≠ 0) {u : ℤ_[p]} {v : ZMod p}
    (hv : v ≠ 0) (hu : PadicInt.toZMod u = v ^ 2) : IsSquare u := by
  let a : ℤ_[p] := (v.val : ℤ_[p])
  have ha : PadicInt.toZMod a = v := by
    simp [a]
  let F : (ℤ_[p])[X] := X ^ 2 - C u
  have hnormF : ‖a^2-u‖ < 1 := by
    apply norm_lt_one_of_residue_zero
    simp [ha,hu]
  have hd : ‖(2:ℤ_[p])*a‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    by_contra hn
    have hmem : (2:ℤ_[p])*a ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal _).mpr hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_mul, map_ofNat, ha] at hmem
    exact (mul_ne_zero h2 hv) hmem
  have hf (x : ℤ_[p]) : F.aeval x = x ^ 2 - u := by simp [F]
  have hfd : F.derivative.aeval a = 2*a := by
    simp [F, pow_two, Polynomial.derivative_mul, two_mul]
  have hH : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    simpa only [hf, hfd, hd, one_pow] using hnormF
  obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hH
  refine ⟨z, ?_⟩
  rw [hf, sub_eq_zero, pow_two] at hz
  exact hz.symm

/-- The actual lcm-cleared critical and harmonic polynomials, defined
over any coefficient ring so that reduction is literal coefficient mapping. -/
@[expose] public noncomputable def criticalPoly (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∑ j ∈ range (m+1), X^j

@[expose] public noncomputable def clearedPoly (R : Type*) [CommRing R] (n L : ℕ) : R[X] :=
  C (L : R) + ∑ j ∈ Icc 1 n, monomial j ((L / j : ℕ) : R)

private theorem criticalPoly_natDegree_le {R : Type*} [CommRing R] (m : ℕ) :
    (criticalPoly R m).natDegree ≤ m := by
  unfold criticalPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_X_pow_le j).trans (Nat.le_of_lt_succ (mem_range.mp hj))

private theorem criticalPoly_coeff_zero {R : Type*} [CommRing R] (m : ℕ) :
    (criticalPoly R m).coeff 0 = 1 := by
  simp [criticalPoly, coeff_X_pow]

private theorem criticalPoly_coeff_top {R : Type*} [CommRing R] (m : ℕ) :
    (criticalPoly R m).coeff m = 1 := by
  simp [criticalPoly, coeff_X_pow]

/-- The lcm-cleared critical resultant is an actual p-adic square in the
first band. No separability after reduction is assumed, so p may divide n. -/
public theorem critical_resultant_square_of_monomial {p n L q m : ℕ}
    [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (hdegree : n-1 = 2*m) (hq : q ≤ n)
    {c : ZMod p} (hc : c ≠ 0)
    (hmon : clearedResidue p n L = monomial q c) :
    IsSquare ((criticalPoly (ℤ_[p]) (n-1)).resultant
      (clearedPoly (ℤ_[p]) n L) (n-1) n) := by
  let G := criticalPoly (ℤ_[p]) (n-1)
  let A := clearedPoly (ℤ_[p]) n L
  let φ : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have hG : G.map φ = criticalPoly (ZMod p) (n-1) := by
    simp [G,φ,criticalPoly,Polynomial.map_sum]
  have hA : A.map φ = C c * X^q := by
    rw [C_mul_X_pow_eq_monomial, ← hmon]
    simp [A,φ,clearedPoly,clearedResidue,Polynomial.map_sum]
  have hpow : (-1 : ZMod p)^((n-1)*q) = 1 := by
    rw [hdegree, Nat.mul_assoc, pow_mul]
    simp
  have hres : (criticalPoly (ZMod p) (n-1)).resultant (X^q) (n-1) n = 1 := by
    let G' := criticalPoly (ZMod p) (n-1)
    have hq' : q+(n-q) = n := by omega
    calc
      G'.resultant (X^q) (n-1) n = G'.resultant (X^q) (n-1) (q+(n-q)) := by rw [hq']
      _ = _ := by
        rw [resultant_add_right_deg _ _ _ _ _ (natDegree_X_pow_le q),
          resultant_X_pow_right _ _ _ (criticalPoly_natDegree_le _),
          criticalPoly_coeff_top, criticalPoly_coeff_zero, hpow]
        simp
  apply square_of_nonzero_square_residue (v := c^m) h2 (pow_ne_zero _ hc)
  change φ (G.resultant A (n-1) n) = _
  rw [← resultant_map_map, hG, hA, resultant_C_mul_right, hres, mul_one,
    hdegree, Nat.mul_comm 2 m, pow_mul]

end Yamamura.Research.SimultaneousFirstBand
