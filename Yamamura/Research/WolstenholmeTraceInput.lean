module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.WolstenholmeTraceInput

/-- Frobenius additivity over finite sums in characteristic `p`: the power-sum
trace is invariant under raising each monomial to the `p`th power. This is the
cyclic invariance input behind the trace projections of the harmonic power
polynomials. -/
public theorem sum_pow_eq_sum_pow_char {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] {ι : Type*} (s : Finset ι) (x : ι → R) :
    (∑ i ∈ s, x i) ^ p = ∑ i ∈ s, (x i) ^ p := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simp [zero_pow hp]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char (R := R) (p := p), ih]

/-- Monomial trace vanishing: for a nontrivial `q`th root of unity, the
complete-period geometric sum vanishes. -/
public theorem geom_sum_eq_zero_of_pow_eq_one {F : Type*} [Field F] {x : F} {q : ℕ}
    (hx : x ^ q = 1) (hne : x ≠ 1) :
    ∑ j ∈ Finset.range q, x ^ j = 0 := by
  have hgeom : (x - 1) * ∑ j ∈ Finset.range q, x ^ j = x ^ q - 1 :=
    mul_geom_sum x q
  rw [hx, sub_self] at hgeom
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hne
  exact (mul_eq_zero.mp hgeom).resolve_left hx1

/-- The Wolstenholme pairing core: reflected harmonic terms pair to a multiple
of the modulus, `1/j + 1/(q-j) = q · (j(q-j))⁻¹`. This is the q-divisibility
input for the harmonic trace layers. -/
public theorem harmonic_pairing {F : Type*} [Field F] {q j : F}
    (hj : j ≠ 0) (hqj : q - j ≠ 0) :
    j⁻¹ + (q - j)⁻¹ = q * (j * (q - j))⁻¹ := by
  field_simp
  ring

/-- Truncated-log depth arithmetic: the defect layer `q⁷` factors through the
harmonic leading layer `q³` and the trace correction layers `q⁴, q⁵`. -/
public theorem depth_factorization (q : ℕ) :
    q ^ 7 = q ^ 3 * q ^ 4 ∧ q ^ 7 = q ^ 5 * q ^ 2 ∧ q ^ 6 = q ^ 3 * q ^ 3 := by
  exact ⟨by ring, by ring, by ring⟩

end Yamamura.Research.WolstenholmeTraceInput
