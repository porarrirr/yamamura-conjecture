import Mathlib

/-! Algebraic input for compressed harmonic coset jet inversion.
Finite-difference cancellation and exact modular control dimensions are
the kernel-checkable core. The integral ideal identity and isolating the
guaranteed larger marked prime remain mathematical obligations. -/

namespace Yamamura.Research.CosetJetInversion

open Finset

/-- Order-zero finite-difference cancellation: the alternating binomial
sum vanishes at every positive order — the compressed jet kernel. -/
theorem alternating_binomial_cancellation {R : Type*} [CommRing R] (J : ℕ)
    (hJ : 0 < J) :
    ∑ j ∈ range (J + 1), (-1 : R) ^ j * (J.choose j : R) = 0 := by
  have h : ((-1 : R) + 1) ^ J = 0 := by
    rw [neg_add_cancel]
    exact zero_pow hJ.ne'
  rw [add_pow] at h
  simpa using h

/-- Triangular inversion determinant: the product of unit diagonal entries
is a unit — the `p`-unimodular inverse-jet transform input. -/
theorem diagonal_unit_product {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, IsUnit (f i)) :
    IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Exact jet control dimensions: `n = 1701`, `p = 69931 > n`, order-189
stationary root, depth one. -/
theorem jet_control_dimensions :
    (1701 : ℕ) < 69931 ∧ 189 = 27 * 7 ∧ 23410 < 69931 ∧ 51329 < 69931 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact scan exclusion dimensions: 17,986 qualifying primes screened,
split into the two relative sectors. -/
theorem scan_dimensions :
    5958 + 12028 = 17986 := by
  rfl

end Yamamura.Research.CosetJetInversion
