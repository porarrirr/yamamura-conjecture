module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorization.Basic

/-! # The cost of odd contacts after deleting matched pairs

A finite-ring inequality, the ramified allocation, and the product argument.
The local symbols and the identification of the contact counts are separate
number-theoretic inputs. The ring may have zero divisors.
-/

public section
namespace Yamamura.Research.OddContactCost

open Finset

/-- Equal nonzero signs on all differences distinguish ordered pairs. -/
theorem difference_injective {K : Type*} [CommRing K] {r : ℕ}
    (t : ℤ) (ht : t ≠ 0)
    (χ : K → ℤ) (hzero : χ 0 = 0) (hmul : ∀ a b, χ (a * b) = χ a * χ b)
    (c : K) (hc : χ c = -1) (u : Fin r → K)
    (hdiff : ∀ i j, i ≠ j → χ (u i - u j) = t) :
    Function.Injective (fun a : Fin r × Fin r => u a.1 - c * u a.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change u i - c * u j = u k - c * u l at h
  have he : u i - u k = c * (u j - u l) := by
    rw [mul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp h
  have hs := congrArg χ he
  rw [hmul, hc, neg_one_mul] at hs
  by_cases hik : i = k
  · by_cases hjl : j = l
    · rw [hik, hjl]
    rw [hik, sub_self, hzero, hdiff j l hjl] at hs
    omega
  rw [hdiff i k hik] at hs
  by_cases hjl : j = l
  · rw [hjl, sub_self, hzero] at hs
    omega
  rw [hdiff j l hjl] at hs
  omega

/-- Move one point to infinity by taking reciprocals of differences.
The signs of the other differences then become constant. This works
in a product of fields, with the inverses supplied only where needed. -/
theorem projective_card {K : Type*} [CommRing K] [Fintype K] {r : ℕ}
    (t : ℤ) (ht : t ≠ 0)
    (χ : K → ℤ) (hzero : χ 0 = 0) (hmul : ∀ a b, χ (a * b) = χ a * χ b)
    (c : K) (hc : χ c = -1) (a : K) (w v : Fin r → K)
    (hinv : ∀ i, v i * (w i - a) = 1)
    (hnz : ∀ i, χ (w i - a) ≠ 0)
    (hsign : ∀ i j, i ≠ j →
      χ (w j - w i) = t * (χ (w i - a) * χ (w j - a))) :
    r ^ 2 ≤ Fintype.card K := by
  have hdiff : ∀ i j, i ≠ j → χ (v i - v j) = t := by
    intro i j hij
    have he : (v i - v j) * ((w i - a) * (w j - a)) = w j - w i := by
      rw [sub_mul, ← mul_assoc, hinv, one_mul, mul_left_comm (v j), hinv, mul_one]
      exact sub_sub_sub_cancel_right _ _ _
    have hs := congrArg χ he
    rw [hmul, hmul, hsign i j hij] at hs
    exact mul_right_cancel₀ (mul_ne_zero (hnz i) (hnz j)) hs
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
    Fintype.card_le_of_injective _ (difference_injective t ht χ hzero hmul c hc v hdiff)

/-- If every difference of distinct labels has the same nonzero sign, a signed
difference of two independently chosen labels encodes the pair. -/
theorem constant_card {K : Type*} [CommRing K] [Fintype K] {r : ℕ}
    (t : ℤ) (ht : t ≠ 0)
    (χ : K → ℤ) (hzero : χ 0 = 0) (hmul : ∀ a b, χ (a * b) = χ a * χ b)
    (c : K) (hc : χ c = -1) (u : Fin r → K) (hunit : ∀ i, χ (u i) = 1)
    (hdiff : ∀ i j, i ≠ j → χ (u i - u j) = t) :
    r ^ 2 < Fintype.card K := by
  let f : Fin r × Fin r → K := fun a => u a.1 - c * u a.2
  have hinj : Function.Injective f := by
    exact difference_injective t ht χ hzero hmul c hc u hdiff
  have hmiss : (0 : K) ∉ Set.range f := by
    rintro ⟨⟨i,j⟩, h⟩
    change u i - c * u j = 0 at h
    have hs := congrArg χ (sub_eq_zero.mp h)
    rw [hunit, hmul, hc, hunit] at hs
    omega
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
    Fintype.card_lt_of_injective_of_notMem f hinj hmiss

/-- The negative sign supplies the multiplier from the labels themselves. -/
theorem signed_card {K : Type*} [CommRing K] [Fintype K] {r : ℕ} (hr : 1 < r)
    (χ : K → ℤ) (hzero : χ 0 = 0) (hmul : ∀ a b, χ (a * b) = χ a * χ b)
    (u : Fin r → K) (hunit : ∀ i, χ (u i) = 1)
    (hdiff : ∀ i j, i ≠ j → χ (u i - u j) = -1) :
    r ^ 2 < Fintype.card K := by
  let x : Fin r := ⟨0, by omega⟩
  let y : Fin r := ⟨1, hr⟩
  let c := u x - u y
  have hc : χ c = -1 := hdiff x y (by simp [x, y])
  exact constant_card (-1) (by decide) χ hzero hmul c hc u hunit hdiff

/-- Interchange two products of the same signs. An even full block with
constant negative sign forces any component with constant sign to be even. -/
theorem component_even {α β : Type*} (I : Finset α) (J : Finset β)
    (x : α → β → ℤ) (t : ℤ) (ht : t * t = 1)
    (full : ∀ i ∈ I, ∏ j ∈ J, x i j = -1)
    (part : ∀ j ∈ J, ∏ i ∈ I, x i j = t)
    (hJ : Even J.card) : Even I.card := by
  have he : (-1 : ℤ) ^ I.card = t ^ J.card := by
    calc
      (-1 : ℤ) ^ I.card = ∏ i ∈ I, ∏ j ∈ J, x i j := by
        rw [prod_congr rfl full, prod_const]
      _ = ∏ j ∈ J, ∏ i ∈ I, x i j := prod_comm
      _ = t ^ J.card := by rw [prod_congr rfl part, prod_const]
  obtain ⟨k, hk⟩ := hJ
  rw [hk, ← two_mul, pow_mul, pow_two, ht, one_pow] at he
  by_contra h
  obtain ⟨l, hl⟩ := Nat.not_even_iff_odd.mp h
  rw [hl, pow_succ, pow_mul, pow_two] at he
  simp at he

/-- One ramified orbit accounts for at most two radicals. Its multiplicity
in the reduced gcd is at least (p² - 1)f, even at the root 1. -/
theorem ramified_slots {p f : ℕ} (hp : 3 ≤ p) (hf : 0 < f) :
    2 * (2 * (f + 1)) ≤ 2 * (((p ^ 2 - 1) * f) / 2) := by
  have h := Nat.pow_le_pow_left hp 2
  have hb : 8 * f ≤ (p ^ 2 - 1) * f := Nat.mul_le_mul_right f (by omega)
  omega

/-- The first constructor is used for the product of residue fields after
matching. The second allocates at least p^(2(f+1)) for a wild orbit. -/
inductive Block (r size : ℕ) : Prop where
  | signed {K : Type} [CommRing K] [Fintype K]
      (χ : K → ℤ) (hzero : χ 0 = 0) (hmul : ∀ a b, χ (a * b) = χ a * χ b)
      (u : Fin r → K) (hunit : ∀ i, χ (u i) = 1)
      (hdiff : ∀ i j, i ≠ j → χ (u i - u j) = -1)
      (hsize : Fintype.card K = size)
  | wild (p f : ℕ) (hr : r < p ^ (f+1)) (hsize : p ^ (2*(f+1)) ≤ size)

theorem Block.bound {r size : ℕ} (b : Block r size) (hr : 1 < r) :
    r ^ 2 < size := by
  cases b with
  | signed χ hz hm u hu hd hs =>
    rw [← hs]
    exact signed_card hr χ hz hm u hu hd
  | wild p f h hs =>
    apply lt_of_lt_of_le _ hs
    rw [mul_comm 2, pow_mul]
    exact Nat.pow_lt_pow_left h (by decide)

/-- After paired removals, the product of the remaining sizes times
the square of the removal cost is at most the square of the budget.
This version also permits dropping rows at odd columns. -/
theorem paired_le {R P : Finset ℕ} (g del : ℕ → ℕ) (slots : ℕ → ℕ → ℕ)
    (hp : ∀ p ∈ P, 0 < p)
    (space : ∀ p ∈ P, (∑ r ∈ R, slots r p) + 2 * del p ≤ 2 * (g p / 2)) :
    (∏ p ∈ P, ∏ r ∈ R, p ^ slots r p) * (∏ p ∈ P, p ^ del p) ^ 2 ≤
      (∏ p ∈ P, p ^ (g p / 2)) ^ 2 := by
  rw [← Finset.prod_pow, ← prod_mul_distrib, ← Finset.prod_pow]
  apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
  intro p h
  rw [prod_pow_eq_pow_sum, ← pow_mul, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (hp p h) (by have := space p h; omega)

/-- Non-strict version for the larger sets of labels after projection. -/
theorem weighted_le {R P : Finset ℕ} (g del weight : ℕ → ℕ) (slots : ℕ → ℕ → ℕ)
    (hp : ∀ p ∈ P, 0 < p)
    (bounds : ∀ r ∈ R, weight r ^ 2 ≤ ∏ p ∈ P, p ^ slots r p)
    (space : ∀ p ∈ P, (∑ r ∈ R, slots r p) + 2 * del p ≤ 2 * (g p / 2)) :
    (∏ r ∈ R, weight r) * (∏ p ∈ P, p ^ del p) ≤ ∏ p ∈ P, p ^ (g p / 2) := by
  have hrows : (∏ r ∈ R, weight r) ^ 2 ≤ ∏ r ∈ R, ∏ p ∈ P, p ^ slots r p := by
    rw [← Finset.prod_pow]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) bounds
  rw [prod_comm] at hrows
  have h := le_trans (Nat.mul_le_mul_right _ hrows) (paired_le g del slots hp space)
  rw [← mul_pow] at h
  exact le_of_not_gt fun hgt => (not_lt.mpr h) (Nat.pow_lt_pow_left hgt (by decide))

/-- `g p` counts geometric roots with gcd multiplicity. The deletions
consume two slots at a time. The leftover count is even when the
rational valuation is even. -/
theorem cost {R P : Finset ℕ} (g del : ℕ → ℕ) (slots : ℕ → ℕ → ℕ)
    (hne : R.Nonempty) (hr : ∀ r ∈ R, 1 < r) (hp : ∀ p ∈ P, 0 < p)
    (blocks : ∀ r ∈ R, Block r (∏ p ∈ P, p ^ slots r p))
    (space : ∀ p ∈ P, (∑ r ∈ R, slots r p) + 2 * del p ≤ g p)
    (parity : ∀ p ∈ P, Even (∑ r ∈ R, slots r p)) :
    (∏ r ∈ R, r) * (∏ p ∈ P, p ^ del p) < ∏ p ∈ P, p ^ (g p / 2) := by
  have hrows : (∏ r ∈ R, r) ^ 2 < ∏ r ∈ R, ∏ p ∈ P, p ^ slots r p := by
    rw [← Finset.prod_pow]
    exact prod_lt_prod_of_nonempty₀ (fun r h => Nat.pow_pos (by have := hr r h; omega))
      (fun r h => (blocks r h).bound (hr r h)) hne
  rw [prod_comm] at hrows
  have hd : 0 < ∏ p ∈ P, p ^ del p :=
    prod_pos fun p h => Nat.pow_pos (hp p h)
  have hprod := Nat.mul_lt_mul_of_pos_right hrows (Nat.pow_pos (n := 2) hd)
  rw [← mul_pow] at hprod
  have hsq : ((∏ r ∈ R, r) * (∏ p ∈ P, p ^ del p)) ^ 2 <
      (∏ p ∈ P, p ^ (g p / 2)) ^ 2 := by
    apply lt_of_lt_of_le hprod
    apply paired_le g del slots hp
    intro p h
    obtain ⟨k,hk⟩ := parity p h
    have := space p h
    omega
  exact lt_of_not_ge fun h => (not_le.mpr hsq) (Nat.pow_le_pow_left h 2)

/-- If even norm valuations give even remaining counts, a
failed size bound exhibits an odd rational valuation. This also works
when some matched pairs have been removed. -/
theorem odd_of_small {R P : Finset ℕ} (g del : ℕ → ℕ) (slots : ℕ → ℕ → ℕ)
    {W : ℕ} (hne : R.Nonempty) (hr : ∀ r ∈ R, 1 < r) (hp : ∀ p ∈ P, p.Prime)
    (blocks : ∀ r ∈ R, Block r (∏ p ∈ P, p ^ slots r p))
    (space : ∀ p ∈ P, (∑ r ∈ R, slots r p) + 2 * del p ≤ g p)
    (parity : ∀ p ∈ P, Even (W.factorization p) → Even (∑ r ∈ R, slots r p))
    (small : (∏ p ∈ P, p ^ (g p / 2)) ≤ (∏ r ∈ R, r) * (∏ p ∈ P, p ^ del p)) :
    ∃ p ∈ P, p.Prime ∧ Odd (W.factorization p) := by
  by_contra h
  apply (not_lt.mpr small)
  apply cost g del slots hne hr (fun p hmem => (hp p hmem).pos) blocks space
  intro p hmem
  exact parity p hmem (Nat.not_odd_iff_even.mp fun ho => h ⟨p, hmem, hp p hmem, ho⟩)

end Yamamura.Research.OddContactCost
