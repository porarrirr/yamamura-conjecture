module

public import Yamamura.Research.OddSquareCriterion
public import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic

/-! # Band two from a divisor of the shifted degree

These implications do not assert that a prime with the required cofactor and
character exists. The exponent of the prime in the band is arbitrary.
-/

@[expose] public section
namespace Yamamura.Research.OddSquare.Cofactor

/-- If the cofactor is one modulo the order bound, division by it leaves the
same exponent modulo that bound. No primality or nonzero condition on `z` is needed. -/
theorem exponent_reduce {p n A D r : ℕ} {z : ZMod p}
    (hn : 0 < n) (hA : 0 < A) (ha : A ∣ n - 1) (hd : D ∣ n - 1)
    (hcop : Nat.Coprime A D) (hcon : D ≡ 1 [MOD r])
    (hpow : (2 : ZMod p) ^ (A * D) = z) (hperiod : z ^ r = 1) :
    (2 : ZMod p) ^ n = 2 * z ^ (((n - 1) / A) % r) := by
  obtain ⟨j, hj⟩ := hcop.mul_dvd_of_dvd_of_dvd ha hd
  have hdiv : (n - 1) / A = D * j := by
    rw [hj, mul_assoc, Nat.mul_div_cancel_left _ hA]
  have hmod : D * j % r = j % r := by
    have h := hcon.mul_right j
    rw [one_mul] at h
    exact h
  rw [hdiv, hmod, ← pow_eq_pow_mod j hperiod, show n = A * D * j + 1 by omega,
    pow_succ, pow_mul, hpow, mul_comm]

/-- A cofactor certificate for the actual Band-2 test, not for a surrogate
discriminant. -/
theorem detects {m p e A D r : ℕ} {z : ZMod p}
    (hp : p.Prime) (h5 : 5 ≤ p) (he : 0 < e)
    (hl : 2 * p ^ e ≤ m ^ 2) (hu : m ^ 2 < 3 * p ^ e)
    (hA : 0 < A) (ha : A ∣ m ^ 2 - 1) (hd : D ∣ m ^ 2 - 1)
    (hcop : Nat.Coprime A D) (hcon : D ≡ 1 [MOD r])
    (hpow : (2 : ZMod p) ^ (A * D) = z) (hperiod : z ^ r = 1)
    (hs : ¬ IsSquare (3 * (2 * z ^ (((m ^ 2 - 1) / A) % r) + 1))) :
    Detects m p := by
  have hpe := pow_pos hp.pos e
  refine ⟨hp, h5, ⟨e, he, hl, hu⟩, ?_⟩
  rw [exponent_reduce (by omega : 0 < m ^ 2) hA ha hd hcop hcon hpow hperiod]
  exact hs

private theorem two_ne_zero {p : ℕ} (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  change ((2 : ℕ) : ZMod p) ≠ 0
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

/-- Euler sign `-1` rules out squares, including zero. -/
theorem not_square_of_sign {p : ℕ} {x : ZMod p} (hp : p.Prime) (h5 : 5 ≤ p)
    (hs : x ^ (p / 2) = -1) : ¬ IsSquare x := by
  let : Fact p.Prime := ⟨hp⟩
  rintro ⟨y, hy⟩
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [hy, ← pow_two, ← pow_mul, show 2 * (p / 2) = p - 1 by omega] at hs
  by_cases h : y = 0
  · rw [h, zero_pow (by omega)] at hs
    exact one_ne_zero (neg_eq_zero.mp hs.symm)
  rw [ZMod.pow_card_sub_one_eq_one h] at hs
  exact two_ne_zero h5 (by linear_combination hs)

/-- The odd-index input, including index three. The factorization and
congruence give the right reduced exponent without dividing by the cofactor
in a finite field. The sign is the Euler sign of the whole reduced seed. -/
theorem detects_from_index {m p e ℓ u D : ℕ} {z : ZMod p}
    (hp : p.Prime) (h5 : 5 ≤ p) (he : 0 < e)
    (hl : 2 * p ^ e ≤ m ^ 2) (hu : m ^ 2 < 3 * p ^ e)
    (hm : m % 2 = 1) (hℓ : 0 < ℓ)
    (hfac : p - 1 = ℓ ^ u * (2 * D) * ℓ) (hcon : 2 * D ≡ 1 [MOD ℓ])
    (hodd : Odd D) (ha : ℓ ^ u ∣ m ^ 2 - 1) (hd : D ∣ m ^ 2 - 1)
    (hz : (2 : ZMod p) ^ ((p - 1) / ℓ) = z)
    (hs : (3 * (2 * z ^ (((m ^ 2 - 1) / ℓ ^ u) % ℓ) + 1)) ^ (p / 2) = -1) :
    Detects m p := by
  let : Fact p.Prime := ⟨hp⟩
  have h2d : 2 * D ∣ m ^ 2 - 1 := by
    have hmo := Nat.odd_iff.mp ((Nat.odd_iff.mpr hm).pow (n := 2))
    exact (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd (by omega) hd
  have hc : Nat.Coprime (ℓ ^ u) (2 * D) := by
    have hc' : Nat.Coprime (2 * D) ℓ :=
      Nat.coprime_of_mul_modEq_one 1 (by rw [mul_one]; exact hcon)
    exact hc'.symm.pow_left u
  rw [hfac, Nat.mul_div_cancel _ hℓ] at hz
  have hper : z ^ ℓ = 1 := by
    rw [← hz, ← pow_mul, ← hfac, ZMod.pow_card_sub_one_eq_one (two_ne_zero h5)]
  exact detects hp h5 he hl hu (pow_pos hℓ u) ha h2d hc hcon hz hper
    (not_square_of_sign hp h5 hs)

/-- A square root of `-3` would give a nontrivial cube root of unity. -/
theorem not_square_neg_three {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h3 : p % 3 = 2) :
    ¬ IsSquare (-3 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero h5
  have hne : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rintro ⟨x, hx⟩
  let y := (x - 1) / 2
  have hy : 2 * y = x - 1 := by
    exact mul_div_cancel₀ _ h2
  have hq : y ^ 2 + y + 1 = 0 := by
    apply (mul_eq_zero.mp (show (2 : ZMod p) ^ 2 * (y ^ 2 + y + 1) = 0 from ?_)).resolve_left
      (pow_ne_zero _ h2)
    linear_combination (2 * y + x + 1) * hy - hx
  have hy3 : y ^ 3 = 1 := by linear_combination (y - 1) * hq
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 3 ≠ 0)] at hy3
    exact zero_ne_one hy3
  have hf := ZMod.pow_card_sub_one_eq_one hy0
  rw [pow_eq_pow_mod (p - 1) hy3, show (p - 1) % 3 = 1 by omega, pow_one] at hf
  rw [hf] at hq
  exact hne (by linear_combination hq)

/-- Quartic input: a negative quartic sign and the exact binary valuation
of the shifted degree give the reduced seed `-3`. -/
theorem detects_from_quartic {m p e t D : ℕ}
    (hp : p.Prime) (h5 : 5 ≤ p) (he : 0 < e)
    (hl : 2 * p ^ e ≤ m ^ 2) (hu : m ^ 2 < 3 * p ^ e)
    (h3 : p % 3 = 2) (hfac : p - 1 = 2 ^ t * D * 4) (hodd : Odd D)
    (ha : 2 ^ t ∣ m ^ 2 - 1) (hs : ((m ^ 2 - 1) / 2 ^ t) % 2 = 1)
    (hd : D ∣ m ^ 2 - 1) (hz : (2 : ZMod p) ^ ((p - 1) / 4) = -1) :
    Detects m p := by
  have hc := (Nat.coprime_two_left.mpr hodd).pow_left t
  have hcon : D ≡ 1 [MOD 2] := Nat.odd_iff.mp hodd
  rw [hfac, Nat.mul_div_cancel _ (by decide : 0 < 4)] at hz
  refine detects hp h5 he hl hu (by positivity) ha hd hc hcon hz neg_one_sq ?_
  rw [hs, pow_one, show (3 * (2 * (-1) + 1) : ZMod p) = -3 by ring]
  exact not_square_neg_three hp h5 h3

end Yamamura.Research.OddSquare.Cofactor
