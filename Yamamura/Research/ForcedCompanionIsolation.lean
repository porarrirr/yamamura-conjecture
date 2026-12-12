module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Arithmetic bridge for a depth-one integer norm certificate. -/

namespace Yamamura.Research.ForcedCompanionIsolation

/-- The unique-depth-one certificate writes the positive integer norm as a
prime times a unit. A square multiplier elsewhere cannot remove that prime. -/
public theorem not_isSquare_mul_sq_of_prime_unit {p u s : ℕ}
    (hp : p.Prime) (hu : ¬ p ∣ u) (hs : s ≠ 0) :
    ¬ IsSquare ((p * u) * s ^ 2) := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  have hpu : p * u ≠ 0 := Nat.mul_ne_zero hp.ne_zero hu0
  have vp : (p * u).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hu0]
    simp [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hu]
  intro ⟨t, ht⟩
  have ht' : (p * u) * s ^ 2 = t ^ 2 := by simpa [pow_two] using ht
  have hv := congrArg (fun x : ℕ => x.factorization p) ht'
  simp only [Nat.factorization_mul hpu (pow_ne_zero _ hs),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    nsmul_eq_mul, vp] at hv
  omega

/-- At an unramified prime, a certified residue-degree-even or otherwise
even-depth complementary layer can be ignored. This is the integer parity
step; residue-degree hypotheses have to be verified separately. -/
public theorem not_isSquare_prod_of_one_odd {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι → ℕ) (p : ℕ) (j : ι) (hj : j ∈ S)
    (hn : ∀ i ∈ S, a i ≠ 0)
    (hodd : (a j).factorization p % 2 = 1)
    (heven : ∀ i ∈ S, i ≠ j → (a i).factorization p % 2 = 0) :
    ¬ IsSquare (∏ i ∈ S, a i) := by
  have sumval (T : Finset ι) (hT : T ⊆ S) :
      (∏ i ∈ T, a i).factorization p = ∑ i ∈ T, (a i).factorization p := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have hz : a i ≠ 0 := hn i (hT (Finset.mem_insert_self i T))
      have hs : T ⊆ S := fun x hx => hT (Finset.mem_insert_of_mem hx)
      have hprod : (∏ r ∈ T, a r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun r hr => hn r (hs hr))
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.factorization_mul hz hprod,
        Finsupp.add_apply, ih hs]
  have rest : (∑ i ∈ S.erase j, (a i).factorization p) % 2 = 0 := by
    have hz : ∀ i ∈ S.erase j, (a i).factorization p % 2 = 0 := by
      intro i hi
      exact heven i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1
    have sumEven (T : Finset ι)
        (hT : ∀ i ∈ T, (a i).factorization p % 2 = 0) :
        (∑ i ∈ T, (a i).factorization p) % 2 = 0 := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
        rw [Finset.sum_insert hi, Nat.add_mod,
          hT i (Finset.mem_insert_self i T),
          ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))]
    exact sumEven _ hz
  intro ⟨t, ht⟩
  have hsq : (∏ i ∈ S, a i) = t ^ 2 := by simpa [pow_two] using ht
  have h := sumval S (fun _ hx => hx)
  rw [hsq, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] at h
  have heq := Finset.sum_erase_add S (fun i => (a i).factorization p) hj
  omega

/-- At the full local depth of a single zero value, the weighted pencil
cofactor trace is the unweighted trace multiplied by the weight of that root.
This algebraic identity is valid modulo a prime power, not just in a field. -/
public theorem weighted_cofactor_of_zero {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (S : Finset ι) (a w : ι → R) (j : ι) (hj : j ∈ S) (ha : a j = 0) :
    (∑ i ∈ S, w i * ∏ k ∈ S.erase i, a k) =
      w j * ∑ i ∈ S, ∏ k ∈ S.erase i, a k := by
  have zeros (i : ι) (hi : i ≠ j) : (∏ k ∈ S.erase i, a k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, hj⟩) ha
  calc
    _ = w j * (∏ k ∈ S.erase j, a k) := by
      apply Finset.sum_eq_single j
      · intro i _ hi
        rw [zeros i hi, mul_zero]
      · intro h
        exact (h hj).elim
    _ = _ := by
      congr 1
      symm
      apply Finset.sum_eq_single j
      · intro i _ hi
        exact zeros i hi
      · intro h
        exact (h hj).elim

/-- The two verified lower-conductor packets have odd combined response at
translate five. The packet data are independently replayed in Python. -/
public theorem residual_packet_odd :
    (([1, 0, 1, 1, 0, 1, 1, 0] : List ℕ).sum +
      ([0, 0, 0, 1, 1, 1, 0, 1] : List ℕ).sum) % 2 = 1 := by decide

end Yamamura.Research.ForcedCompanionIsolation
