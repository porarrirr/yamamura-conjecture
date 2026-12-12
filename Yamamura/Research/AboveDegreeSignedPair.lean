import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! Algebra behind the independent split-prime certificate. The exhaustive
root product and the cyclotomic place identification are separate exact replays. -/

namespace Yamamura.Research.AboveDegreeSignedPair

open Polynomial

/-- A first-order nilpotent displacement disappears at a stationary evaluation. -/
theorem stationary_eval {R : Type*} [CommRing R] (f : R[X]) {a h : R}
    (h2 : h ^ 2 = 0) (hd : f.derivative.eval a * h = 0) :
    f.eval (a + h) = f.eval a := by
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ h2]
  simpa [mul_comm] using hd

/-- Binary modular powering with fuel, using only small integer intermediates. -/
def modpow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e =>
    let b := modpow m a k (e / 2)
    (b * b * (if e % 2 = 0 then 1 else a)) % m

theorem cast_modpow (m a k e : ℕ) (he : e < 2 ^ k) :
    (modpow m a k e : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he' : e = 0 := by simpa using he
    simp [he', modpow]
  | succ k ih =>
    rw [pow_succ] at he
    have hdiv : e/2 < 2^k := by omega
    have hsplit : e = e/2 + e/2 + e%2 := by omega
    simp only [modpow, ZMod.natCast_mod, Nat.cast_mul, ih _ hdiv]
    conv_rhs => rw [hsplit, pow_add, pow_add]
    by_cases hh : e%2=0
    · simp [hh]
    · have ho : e%2=1 := by omega
      simp [ho]

/-- The actual auxiliary column uses two opposite Euler signs. -/
theorem signed_pair :
    ((172932 : ZMod 213859) ^ 106929) * ((184846 : ZMod 213859) ^ 106929) = -1 := by
  have h1 := cast_modpow 213859 172932 17 106929 (by decide)
  have h2 := cast_modpow 213859 184846 17 106929 (by decide)
  change ((172932 : ℕ) : ZMod 213859) ^ 106929 *
    ((184846 : ℕ) : ZMod 213859) ^ 106929 = -1
  rw [← h1, ← h2]
  decide

theorem q3_bounds : (6 : ℕ) * 2 ^ 16 ≤ 4 * (327 ^ 2) ∧
    4 * (327 ^ 2) < 7 * 2 ^ 16 := by
  norm_num

theorem unit_certificate :
    ((47856 : ZMod 213859) * 201986 * 60269) = 174388 ∧
    ((174388 : ZMod 213859) ^ 106929) = -1 := by
  constructor
  · decide
  · change ((174388 : ℕ) : ZMod 213859) ^ 106929 = -1
    rw [← cast_modpow 213859 174388 17 106929 (by decide)]
    decide

/-- A constant shift keeps the two depths but can change the angular sign. -/
theorem perturbed_unit :
    (47856 : ZMod 213859) * (201986 + 16) * (60269 + 16) = 91642 ^ 2 := by
  decide

end Yamamura.Research.AboveDegreeSignedPair
