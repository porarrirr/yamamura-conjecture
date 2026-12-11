module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace Yamamura.Research.ImaginaryThreeMarks

/-- Inverting all roots multiplies the product of their subtractions by −1
when their number is odd and their product is 1. -/
theorem inverse_product_neg {ι K : Type*} [Field K] (s : Finset ι) (z : ι → K)
    (hn : ∀ i ∈ s, z i ≠ 0) (hp : ∏ i ∈ s, z i = 1) (ho : Odd s.card) :
    (∏ i ∈ s, (1 - (z i)⁻¹)) = -(∏ i ∈ s, (1 - z i)) := by
  calc
    _ = ∏ i ∈ s, ((-(z i)⁻¹) * (1-z i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      field_simp [hn i hi]
      ring
    _ = (∏ i ∈ s, (-(z i)⁻¹)) * ∏ i ∈ s, (1-z i) := Finset.prod_mul_distrib
    _ = _ := by
      have h : (∏ i ∈ s, (-(z i)⁻¹)) = -1 := by
        calc
          _ = ∏ i ∈ s, ((-1 : K) * (z i)⁻¹) := by simp
          _ = _ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib, hp,
              inv_one, mul_one, ho.neg_one_pow]
      rw [h, neg_one_mul]

/-- An anti-invariant element of norm q has square −q. -/
theorem norm_neg_square {R : Type*} [CommRing R] (a a' q : R)
    (h : a'= -a) (hn : a*a'=q) : a^2 = -q := by
  rw [← hn, h]
  ring

/-- An even number of the degree-q relative units descends to a scalar. -/
theorem unit_even_product {R : Type*} [CommRing R] (u q : R) (a : ℕ)
    (h : u^2 = -q) : u^(2*a) = (-q)^a := by rw [pow_mul, h]

/-- q-ramified normalization removes the whole even power of the scalar. -/
theorem ramified_is_square {R : Type*} [Monoid R] (c : R) (n : ℕ)
    (h : n%4=1) : ∃ x : R, x^2=c^((n-1)/2) := by
  use c^((n-1)/4)
  rw [← pow_mul]
  congr 1
  omega

/-- At 2 both Q3 words are 3 modulo 4; the unit sign determines g modulo 4. -/
theorem sign_mod_four (g : ZMod 4) (neg : Bool)
    (h : g * (if neg then -1 else 1) = 3) :
    g = (if neg then 1 else 3) := by
  cases neg
  · simpa using h
  · change g * (-1) = 3 at h
    change g = 1
    calc
      g = g*(-1)*(-1) := by ring
      _ = 1 := by rw [h]; decide

/-- In the 2-split, 3-split case, the same global unit sign occurs
at both embeddings and gives the exact CRT restriction. -/
theorem crt_sign (g : ℕ) (neg : Bool)
    (h8 : g%8 = if neg then 5 else 3)
    (h3 : g%3 = if neg then 2 else 1) :
    g%24 = if neg then 5 else 19 := by
  cases neg <;> simp at * <;> omega

theorem singleton_upper_bounds (n p k : ℕ) (hn : n%24=1)
    (h : (p=2*k*n+1 ∧ p%24=19) ∨ (p+1=2*k*n ∧ p%24=5)) :
    (18*n+1 ≤ p) ∨ (6*n ≤ p+1) := by
  have hmul : (2*k*n)%24=(2*k)%24 := by
    rw [Nat.mul_mod, hn, mul_one, Nat.mod_mod]
  rcases h with ⟨hp, hm⟩ | ⟨hp,hm⟩
  · left
    have hk : 9 ≤ k := by
      have he : (2*k*n+1)%24 = 19 := hp ▸ hm
      rw [Nat.add_mod, hmul] at he
      omega
    calc
      18*n+1 ≤ (2*k)*n+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right n (by omega)) 1
      _ = p := hp.symm
  · right
    have hk : 3 ≤ k := by
      have he : (p+1)%24=6 := by rw [Nat.add_mod, hm]
      rw [hp, hmul] at he
      omega
    exact hp.symm ▸ Nat.mul_le_mul_right n (by omega : 6 ≤ 2*k)

end Yamamura.Research.ImaginaryThreeMarks
