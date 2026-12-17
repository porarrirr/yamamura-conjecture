module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Yamamura.Research.OddSquareGalois
public import Yamamura.Research.TruncatedLogConductorProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A size obstruction to concentrating a whole conductor block at one place -/

public section

namespace Yamamura.Research.RadicalSubgroup

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Gram matrix of the translates of the quadratic character. -/
theorem correlation (hc : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, quadraticChar F (x-a) * quadraticChar F (x-b) =
      (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  by_cases hab : a = b
  · subst b
    have hh (x : F) : quadraticChar F (x-a) * quadraticChar F (x-a) =
        1 - (if a = x then 1 else 0) := by
      by_cases h : a = x
      · simp [h]
      rw [← pow_two, quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm h)), ite_eq_right h, sub_zero]
    simp_rw [hh]
    simp [sum_sub_distrib]
  let e := ((Equiv.subRight a).trans (Equiv.inv F)).trans
    ((Equiv.mulLeft₀ (a-b) (sub_ne_zero.mpr hab)).trans (Equiv.addRight 1))
  have hh (x : F) : quadraticChar F (x-a) * quadraticChar F (x-b) =
      quadraticChar F (e x) - (if a = x then 1 else 0) := by
    change _ = quadraticChar F ((a-b)*(x-a)⁻¹+1) - _
    by_cases h : a = x
    · simp [h]
    have h0 := sub_ne_zero.mpr (Ne.symm h)
    have hmul : (x-a)^2 * ((a-b)*(x-a)⁻¹+1) = (x-a)*(x-b) := by
      rw [pow_two, mul_assoc, mul_add, mul_left_comm (x-a) (a-b),
        mul_inv_cancel₀ h0]
      ring
    rw [ite_eq_right h, sub_zero, ← map_mul, ← hmul, map_mul, quadraticChar_sq_one' h0, one_mul]
  simp_rw [hh]
  rw [sum_sub_distrib, Equiv.sum_comp e (quadraticChar F), quadraticChar_sum_zero hc]
  simp [hab]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Test a set S and its negative with relative weight +1 or -1.
The two row sums need only be constant in the indicated combination. -/
theorem row_bound (hc : ringChar F ≠ 2) (z : ι → F)
    (hinj : Function.Injective z) (hdis : ∀ i j, z i ≠ -z j)
    (t L : ℤ) (ht : t ^ 2 = 1)
    (hrow : ∀ i, (∑ j, (quadraticChar F (z i - z j) +
      t * quadraticChar F (z i + z j))) = L) :
    L^2 ≤ Fintype.card F := by
  classical
  let K (i : ι) (x : F) := quadraticChar F (x - z i) + t * quadraticChar F (x - -z i)
  let A (x : F) := ∑ i, K i x
  have hgram (i j : ι) : (∑ x, K i x * K j x) ≤
      if i = j then 2 * (Fintype.card F : ℤ) else 0 := by
    have expand (a b c d : ℤ) : (a + t * b) * (c + t * d) =
        a*c + t*(a*d) + t*(b*c) + b*d := by
      linear_combination b * d * ht
    simp only [K, expand, sum_add_distrib, ← mul_sum, correlation hc]
    have hn : -z i ≠ z j := (hdis j i).symm
    simp only [ite_eq_right (hdis i j), ite_eq_right hn, neg_inj, hinj.eq_iff]
    split <;> linarith [sq_nonneg (t+1)]
  have htotal : (∑ x, A x ^ 2) ≤
      (Fintype.card ι : ℤ) * (2 * Fintype.card F) := by
    simp only [A, pow_two, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    simp_rw [show ∀ i, (∑ x, ∑ j, K i x * K j x) =
        ∑ j, ∑ x, K i x * K j x from fun i => sum_comm]
    exact (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hgram i j))).trans (by simp)
  have hpos (i : ι) : A (z i) = L := by
    simpa only [A, K, sub_neg_eq_add] using hrow i
  have hneg (i : ι) : A (-z i) ^ 2 = A (z i) ^ 2 := by
    have hsym (j : ι) : K j (-z i) = (quadraticChar F (-1) * t) * K j (z i) := by
      unfold K
      rw [show -z i - z j = -1 * (z i - -z j) by ring,
        show -z i - -z j = -1 * (z i - z j) by ring, map_mul, map_mul]
      linear_combination -quadraticChar F (-1) * quadraticChar F (z i - -z j) * ht
    simp only [A, hsym, ← mul_sum, mul_pow, ht,
      quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)), one_mul]
  let S := univ.image z
  let T := univ.image (fun i => -z i)
  have hst : Disjoint S T := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, hj⟩ := mem_image.mp hy
    exact hdis i j hj.symm
  have hbound : ∑ x ∈ S ∪ T, A x ^ 2 ≤ ∑ x, A x ^ 2 :=
    sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  replace hbound := hbound.trans htotal
  rw [sum_union hst, sum_image hinj.injOn,
      sum_image (show Function.Injective (fun i => -z i) from neg_injective.comp hinj).injOn] at hbound
  simp only [hneg, hpos, sum_const, card_univ, nsmul_eq_mul] at hbound
  have hcard : (0 : ℤ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (Fintype.card ι : ℤ) by omega)
  linarith only [hbound]

/-- The negative differences allow doubling the set without losing the row sum. -/
theorem signed_bound (hc : ringChar F ≠ 2) (z : ι → F)
    (hd : ∀ i j, i ≠ j → quadraticChar F (z i - z j) = -1)
    (hs : ∀ i j, quadraticChar F (z i + z j) = 1) :
    (2 * (Fintype.card ι : ℤ) - 1)^2 ≤ Fintype.card F := by
  classical
  have hinj : Function.Injective z := by
    intro i j h
    by_contra hne
    have := hd i j hne
    simp [h] at this
  have hdis (i j : ι) : z i ≠ -z j := by
    intro h
    have := hs i j
    simp [h] at this
  rw [← neg_sq, neg_sub]
  refine row_bound hc z hinj hdis (-1) _ (by decide) ?_
  intro i
  have ht (j : ι) : quadraticChar F (z i - z j) +
      -1 * quadraticChar F (z i + z j) = (if i = j then 1 else 0) - 2 := by
    rw [hs]
    by_cases h : i = j
    · simp [h]
    rw [hd i j h, ite_eq_right h]
    decide
  simp only [ht, sum_sub_distrib]
  simp [mul_comm]

/-- The sign data needed at a unique odd-depth place. The argument uses
all nonidentity elements, including those of smaller order. -/
theorem subgroup_bound {G : Type*} [Group G] [Fintype G] (ho : Odd (Fintype.card G))
    (hc : ringChar F ≠ 2) (h2 : quadraticChar F 2 = 1) (z : G →* F)
    (hn : ∀ x, x ≠ 1 → quadraticChar F (1 - z x) = -1) :
    (2 * (Fintype.card G : ℤ) - 1)^2 ≤ Fintype.card F := by
  obtain ⟨k, hk⟩ := ho
  have hpow (x : G) : (x^2)^k * x = 1 := by
    rw [← pow_mul, ← pow_succ, ← hk, pow_card_eq_one]
  have hz (x : G) : quadraticChar F (z x) = 1 := by
    have hx := congrArg (fun u => quadraticChar F (z u)) (hpow x)
    have hx0 : z x ≠ 0 := (Group.isUnit x).map z |>.ne_zero
    simp only [map_mul, map_pow, quadraticChar_sq_one hx0, one_pow, one_mul, map_one] at hx
    exact hx
  have hplus (x : G) : quadraticChar F (1 + z x) = 1 := by
    by_cases h : x = 1
    · rw [h, map_one, one_add_one_eq_two, h2]
    have hs : x^2 ≠ 1 := by
      intro he
      exact h (by simpa only [he, one_pow, one_mul] using hpow x)
    have ht := hn _ hs
    rw [map_pow, show 1 - z x ^ 2 = (1 - z x) * (1 + z x) by ring, map_mul, hn x h] at ht
    omega
  apply signed_bound hc z
  · intro i j hij
    have h : i⁻¹ * j ≠ 1 := fun he => hij (inv_mul_eq_one.mp he)
    rw [show z i - z j = z i * (1 - z (i⁻¹ * j)) by
          rw [mul_sub, mul_one, ← map_mul, mul_inv_cancel_left], map_mul, hz, hn _ h, one_mul]
  · intro i j
    rw [show z i + z j = z i * (1 + z (i⁻¹ * j)) by
          rw [mul_add, mul_one, ← map_mul, mul_inv_cancel_left], map_mul, hz, hplus, one_mul]


/-- Rational primes outside the common part which survive the *whole* product. -/
def outside (W H : ℕ) : Finset ℕ :=
  W.primeFactors.filter fun p => ¬ p ∣ H ∧ W.factorization p % 2 = 1

/-- One copy of each common prime suffices in addition to H itself.
The bound on B is imposed after adding the contributions at each prime. -/
theorem budget {W H B C : ℕ} (hw : W ≠ 0) (hh : H ≠ 0)
    (he : W = B * C^2) (hv : ∀ p, p.Prime → B.factorization p ≤ H.factorization p + 1) :
    B ∣ H * (∏ p ∈ H.primeFactors, p) * ∏ p ∈ outside W H, p := by
  have hb := left_ne_zero_of_mul (he ▸ hw : B * C^2 ≠ 0)
  have hc := right_ne_zero_of_mul (he ▸ hw : B * C^2 ≠ 0)
  have hr : (∏ p ∈ H.primeFactors, p) ≠ 0 :=
    ne_zero_of_dvd_ne_zero hh H.prod_primeFactors_dvd
  have hu : (∏ p ∈ outside W H, p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero
  apply (Nat.factorization_le_iff_dvd hb (mul_ne_zero (mul_ne_zero hh hr) hu)).mp
  intro p
  rw [Nat.factorization_mul (mul_ne_zero hh hr) hu, Nat.factorization_mul hh hr,
    Finsupp.add_apply, Finsupp.add_apply]
  by_cases hp : p.Prime
  · have h := hv p hp
    by_cases hd : p ∣ H
    · have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hh⟩
      have hpos := hp.factorization_pos_of_dvd hr (dvd_prod_of_mem (fun x => x) hmem)
      omega
    have hz := Nat.factorization_eq_zero_of_not_dvd hd
    by_cases h0 : B.factorization p = 0
    · omega
    have hvw : W.factorization p = B.factorization p + 2 * C.factorization p := by
      rw [he, Nat.factorization_mul hb hc, Nat.factorization_pow,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hdw : p ∣ W := by
      by_contra hnd
      have := Nat.factorization_eq_zero_of_not_dvd hnd
      omega
    have hmem : p ∈ outside W H := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hdw, hw⟩, hd, by omega⟩
    have hpos := hp.factorization_pos_of_dvd hu (dvd_prod_of_mem (fun x => x) hmem)
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime B hp]
    exact Nat.zero_le _

/-- Primes by which the complementary product may cancel an odd depth.
No odd-depth test on V enters this definition. -/
def crossing (V H M : ℕ) : Finset ℕ :=
  V.primeFactors.filter fun p => ¬ p ∣ H ∧ M.factorization p % 2 = 1

/-- Covering a subproduct V by other conductors requires paying for every
prime outside H at which V itself has odd depth. -/
theorem witness {V H B C M D : ℕ} (hw : V ≠ 0) (hm : M ≠ 0) (hh : H ≠ 0)
    (he : V = B * C^2) (hv : ∀ p, p.Prime → B.factorization p ≤ H.factorization p + 1)
    (hsize : D^2 ≤ B)
    (hsmall : H * (∏ p ∈ H.primeFactors, p) * (∏ p ∈ crossing V H M, p) < D^2) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧ Odd (V.factorization p) ∧ Odd ((V*M).factorization p) := by
  have hsub : ¬outside V H ⊆ crossing V H M := by
    intro hincl
    have hd := dvd_trans (budget hw hh he hv)
      (mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ (fun p => p) hincl))
    have hn : (∏ p ∈ crossing V H M, p) ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero
    have hr := ne_zero_of_dvd_ne_zero hh H.prod_primeFactors_dvd
    exact (not_le.mpr hsmall) (hsize.trans (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hh hr) hn)) hd))
  obtain ⟨p, hp, hnot⟩ := not_subset.mp hsub
  obtain ⟨hpv, hph, ho⟩ := mem_filter.mp hp
  have heven : M.factorization p % 2 ≠ 1 := fun ha => hnot (mem_filter.mpr ⟨hpv, hph, ha⟩)
  refine ⟨p, Nat.prime_of_mem_primeFactors hpv, hph, Nat.odd_iff.mpr ho, Nat.odd_iff.mpr ?_⟩
  rw [Nat.factorization_mul hw hm, Finsupp.add_apply]
  omega

open TruncatedLogConductorProduct

/-- The strict bound for any chosen collection of conductors suffices.
The construction of B, H and the size estimate are number-field inputs. -/
theorem symmetric {m V H B C M D : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (hprod : (conductorProduct (m^2)).natAbs = V*M)
    (hw : V ≠ 0) (hM : M ≠ 0) (hh : H ≠ 0) (he : V = B * C^2)
    (hv : ∀ p, p.Prime → B.factorization p ≤ H.factorization p + 1)
    (hsize : D^2 ≤ B)
    (hsmall : H * (∏ p ∈ H.primeFactors, p) * (∏ p ∈ crossing V H M, p) < D^2) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  obtain ⟨p, _, _, _, hp⟩ := witness hw hM hh he hv hsize hsmall
  rw [← hprod] at hp
  exact (OddSquare.galois_iff hm).mpr
    (discr_not_isSquare_of_odd_conductorProduct (pow_two m) ho hp)

end Yamamura.Research.RadicalSubgroup
