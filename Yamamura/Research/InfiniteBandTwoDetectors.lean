module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Factors
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

namespace Yamamura.InfiniteBandTwoDetectors

private theorem prod_mod_four_one (L : List ℕ)
    (h : ∀ p ∈ L, p % 4 = 1) : L.prod % 4 = 1 := by
  induction L with
  | nil => decide
  | cons p L ih =>
    rw [List.prod_cons, Nat.mul_mod, h p (List.mem_cons_self ..),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem prime_factor_three_mod_four {N : ℕ} (h : N % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 4 = 3 := by
  by_contra! hn
  have ht : ∀ p ∈ N.primeFactorsList, p % 4 = 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have hne : p ≠ 2 := by
      intro hp₂
      rw [hp₂] at hd
      obtain ⟨k,hk⟩ := hd
      omega
    have hopp : p % 2 = 1 := by
      obtain ⟨k,hk⟩ := hprime.odd_of_ne_two hne
      omega
    have hbad := hn p hprime hd
    omega
  have hh := prod_mod_four_one N.primeFactorsList ht
  rw [Nat.prod_primeFactorsList (by omega : N ≠ 0), h] at hh
  contradiction

private theorem two_pow_mod_nine (l : ℕ) :
    2 ^ l % 9 = 2 ^ (l % 6) % 9 := by
  have h6 : 2 ^ 6 % 9 = 1 := by decide
  conv_lhs => rw [← Nat.mod_add_div l 6]
  have hh : ((2 ^ 6) ^ (l / 6)) % 9 = 1 := by
    rw [Nat.pow_mod, h6, one_pow]
    decide
  rw [pow_add, pow_mul, Nat.mul_mod, hh, mul_one, Nat.mod_mod]

theorem detector_divisor {l : ℕ} (hl : l.Prime) (hl4 : l % 4 = 1) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ≠ 3 ∧ p ∣ 2 ^ l + 1 := by
  have hl5 : 5 ≤ l := by have := hl.two_le; omega
  have hl6 : l % 6 = 1 ∨ l % 6 = 5 := by
    have hh : l % 2 = 1 := by
      obtain ⟨k,hk⟩ := hl.odd_of_ne_two (by omega)
      omega
    have hh' : l % 3 ≠ 0 := by
      intro hz
      have hd : 3 ∣ l := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime hl).mp hd with h | h <;> omega
    omega
  have h9 := two_pow_mod_nine l
  have h9' : (2 ^ l + 1) % 9 = 3 ∨ (2 ^ l + 1) % 9 = 6 := by
    rw [Nat.add_mod]
    rcases hl6 with hv | hv <;> rw [hv] at h9 <;> norm_num at h9 <;> omega
  have h3 : 3 ∣ 2 ^ l + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  obtain ⟨N,hN⟩ := h3
  have h4 : 2 ^ l % 4 = 0 := by
    have hh : 4 ∣ 2 ^ l := by
      have hx : l = 2 + (l-2) := by omega
      rw [hx, pow_add]
      exact dvd_mul_right 4 _
    exact Nat.mod_eq_zero_of_dvd hh
  have hn4 : N % 4 = 3 := by omega
  obtain ⟨p,hp,hd,hp4⟩ := prime_factor_three_mod_four hn4
  refine ⟨p,hp,hp4,?_,hN ▸ dvd_mul_of_dvd_right hd 3⟩
  intro he
  rw [he] at hd
  obtain ⟨v,hv⟩ := hd
  omega

theorem detector_exact_order {l : ℕ} (hl : l.Prime) (hl4 : l % 4 = 1) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ orderOf (-2 : ZMod p) = l := by
  obtain ⟨p,hp,hp4,hp3,hd⟩ := detector_divisor hl hl4
  have hodd : Odd l := hl.odd_of_ne_two (by have := hl.two_le; omega)
  have hcast : (2 : ZMod p)^l + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_two, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2^l+1) p).mpr hd
  have hpow : (-2 : ZMod p)^l = 1 := by
    rw [hodd.neg_pow, eq_neg_of_add_eq_zero_left hcast, neg_neg]
  refine ⟨p,hp,hp4,?_⟩
  rcases (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hpow) with h1 | hL
  · have ha := orderOf_eq_one_iff.mp h1
    have hz : (3 : ZMod p) = 0 := calc
      (3 : ZMod p) = 2 + 1 := by norm_num
      _ = 2 + (-2) := by rw [ha]
      _ = 0 := add_neg_cancel _
    have hd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hz)
    rcases (Nat.dvd_prime Nat.prime_three).mp hd3 with h | h
    · exact (hp.ne_one h).elim
    · exact (hp3 h).elim
  · exact hL

theorem fifth_root_loss_rational_margin :
    (2 : ℚ) / (314/100)^2 * (1/3 + (1323/1000)/(9*(981/10000))) < 38/100 := by
  norm_num

/-- Inversion of the geometric numerator has ratio minus an inverse. -/
theorem inversion_ratio {F : Type*} [Field F] {x : F}
    (hx : x ≠ 0) (h1 : x ≠ 1) :
    (x⁻¹ - 1) / (x - 1) = -x⁻¹ := by
  field_simp [hx, sub_ne_zero.mpr h1]
  ring

end Yamamura.InfiniteBandTwoDetectors
