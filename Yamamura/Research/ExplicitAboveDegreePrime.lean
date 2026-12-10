module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.NormNum.Prime

public section

namespace Yamamura.ExplicitAboveDegreePrime
open Polynomial

/-- A degree-preserving linear split over any coefficient ring transforms
the complete resultant into a root evaluation and the complementary resultant. -/
theorem split_resultant {R : Type*} [CommRing R] [Nontrivial R]
    (F Q : R[X]) (r : R) (m : ℕ) (hm : F.natDegree ≤ m) :
    resultant ((X - C r) * Q) F (1 + Q.natDegree) m =
      F.eval r * resultant Q F Q.natDegree m := by
  have hdeg : (X - C r : R[X]).natDegree = 1 := natDegree_X_sub_C r
  rw [← hdeg, resultant_mul_left _ _ _ m hm, hdeg]
  rw [resultant_X_sub_C_left _ _ _ hm]

/-- A factor congruence modulo the square of a prime transfers exact depth
one when the other factor is prime-to-p. -/
theorem depth_one_of_congruent_product (p : ℕ) (hp : p.Prime) (z a b : ℤ)
    (h : z ≡ a*b [ZMOD (p : ℤ)^2])
    (ha : (p : ℤ) ∣ a) (ha2 : ¬ (p : ℤ)^2 ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    (p : ℤ) ∣ z ∧ ¬ (p : ℤ)^2 ∣ z := by
  have hpp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hd : (p : ℤ) ∣ (p : ℤ)^2 := by simp [pow_two]
  constructor
  · simpa [Int.modEq_zero_iff_dvd] using
      (h.of_dvd hd).trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ha b))
  · intro hz
    have hab : (p : ℤ)^2 ∣ a*b :=
      Int.modEq_zero_iff_dvd.mp (h.symm.trans (Int.modEq_zero_iff_dvd.mpr hz))
    obtain ⟨a', rfl⟩ := ha
    have hab' : (p : ℤ) ∣ a' * b := by
      rw [pow_two, mul_assoc] at hab
      exact (mul_dvd_mul_iff_left hpp.ne_zero).mp hab
    rcases hpp.dvd_mul.mp hab' with h' | h'
    · apply ha2
      simpa [pow_two] using mul_dvd_mul_left (p : ℤ) h'
    · exact hb h'

theorem prime_761671 : Nat.Prime 761671 := by norm_num

theorem lifted_root_and_depth :
    (480455225158 : ℕ) % 761671 = 13397 ∧
    (480455225158 : ℕ)^7 % 580142712241 = 1 ∧
    (13397 : ℕ)^7 % 761671 = 1 ∧
    (13397 : ℕ) ≠ 1 ∧
    (215625251745 : ℕ) = 761671 * 283095 ∧
    0 < (283095 : ℕ) ∧ 283095 < 761671 ∧ 441 < 761671 := by decide

/-- Inverse candidate by decreasing denominator. The finite certificate
separately checks every modular inverse used in the Horner evaluation. -/
def inverseTrial (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, a => if a = 1 then 1 else
      (m - ((m/a) * inverseTrial m fuel (m%a))%m)%m

def inverseChecks (m start : ℕ) : Bool :=
  (List.range 21).all fun j =>
    let d := start-j
    (d * inverseTrial m 24 d) % m == 1

/-- Repeated blocks run from denominator 441 down to 1. -/
def harmonicChunk (m x start a : ℕ) : ℕ :=
  (List.range 21).foldl (fun b j => (b*x + inverseTrial m 24 (start-j))%m) a

def harmonicPrefix (m x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => harmonicChunk m x (441-21*i) (harmonicPrefix m x i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem normalized_horner_761671 :
    (harmonicPrefix 580142712241 480455225158 21 * 480455225158 + 1) %
      580142712241 = 215625251745 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem all_761671_denominator_inverses :
    (List.range 21).all (fun i => inverseChecks 580142712241 (441-21*i)) = true := by
  decide

end Yamamura.ExplicitAboveDegreePrime
