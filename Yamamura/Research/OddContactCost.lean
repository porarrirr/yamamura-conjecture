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
    rw [← Finset.prod_pow, ← prod_mul_distrib, ← Finset.prod_pow]
    apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p h
    rw [prod_pow_eq_pow_sum, ← pow_mul, ← pow_add, ← pow_mul]
    obtain ⟨k,hk⟩ := parity p h
    have := space p h
    exact Nat.pow_le_pow_right (hp p h) (by omega)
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
