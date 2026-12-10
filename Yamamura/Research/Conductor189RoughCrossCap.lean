import Mathlib

/-!
Finite algebraic inputs for the conductor-189 rough cross-cap exclusion.
The resultant norm computation and the rough modulus tower are separate.
-/

namespace Yamamura.Research.Conductor189RoughCrossCap

/-- Rough-gcd exclusion: when the pairwise gcd strips to `1`,
    no nontrivial common divisor survives. -/
theorem rough_gcd_exclusion {a b d : ℕ} (hgcd : Nat.gcd a b = 1)
    (hda : d ∣ a) (hdb : d ∣ b) : d = 1 := by
  have hdvd : d ∣ Nat.gcd a b := Nat.dvd_gcd hda hdb
  rw [hgcd] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- Collision exclusion for primes: no prime can divide both resultants
    once their gcd is `1`. -/
theorem prime_collision_excluded {a b p : ℕ} (hgcd : Nat.gcd a b = 1)
    (hp : Nat.Prime p) : ¬ (p ∣ a ∧ p ∣ b) := by
  intro ⟨hpa, hpb⟩
  have h1 : p = 1 := rough_gcd_exclusion hgcd hpa hpb
  exact hp.ne_one h1

/-- Cyclic geometric norm factorization: the kernel-checked core of the
    `(x^n - 1)/(x - 1)` cyclic norm telescope. -/
theorem cyclic_norm_factor {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x - 1) * ∑ i ∈ Finset.range n, x ^ i = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Coprimality is inherited by divisors. -/
theorem coprime_of_dvd {a b a' : ℕ} (h : Nat.Coprime a b) (ha' : a' ∣ a) :
    Nat.Coprime a' b :=
  Nat.Coprime.coprime_dvd_left ha' h

/-- Exact control arithmetic: the strict-Q3 control is the square
    `1750329 = 1323²` and `189 = 27 * 7` splits the conductor. -/
theorem control_certificates :
    1750329 = 1323 ^ 2 ∧ 1323 % 2 = 1 ∧ 189 = 27 * 7 ∧ 1701 = 9 * 189 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

end Yamamura.Research.Conductor189RoughCrossCap
