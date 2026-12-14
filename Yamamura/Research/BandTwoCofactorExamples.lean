module

public import Yamamura.Research.BandTwoCofactor
import Mathlib.Tactic.Primality

/-! # Large odd-square examples for the Band-2 cofactor tests

All band inequalities, cofactors, Euler signs and dyadic blocks are checked
with natural-number computations. The powers of two in the original test
have exponentially large exponents and are never expanded.
-/

@[expose] public section
namespace Yamamura.Research.OddSquare.Cofactor

open Mathlib.Tactic.Primality

/-- Strict third-quarter examples past the finite verification threshold.
The last field contradicts, not establishes, the residual condition. -/
def Certified (m p : ℕ) : Prop :=
  1284239 ≤ m ∧ m % 2 = 1 ∧ ThirdQuarter m ∧ Detects m p

theorem Certified.tower {m p : ℕ} (h : Certified m p) (a : ℕ) :
    ¬ IsSquare (truncatedLog ((m * p ^ a) ^ 2)).discr ∧
    Nonempty ((truncatedLog ((m * p ^ a) ^ 2)).Gal ≃* Equiv.Perm (Fin ((m * p ^ a) ^ 2))) :=
  h.2.2.2.tower h.2.1 a

private theorem quarter {m b : ℕ} (hl : 2 ^ b ≤ m ^ 2) (hu : m ^ 2 < 2 ^ (b + 1))
    (ht : m ^ 2 / 2 ^ (b - 2) = 6) : ThirdQuarter m := by
  unfold ThirdQuarter
  rw [Nat.log_eq_of_pow_le_of_lt_pow hl hu]
  exact ht

private theorem quarter_test {m p b : ℕ}
    (ht : 1284239 ≤ m ∧ m % 2 = 1 ∧ 2 ^ b ≤ m ^ 2 ∧ m ^ 2 < 2 ^ (b + 1) ∧
      m ^ 2 / 2 ^ (b - 2) = 6)
    (hd : Detects m p) : Certified m p := by
  obtain ⟨hlo, ho, hl, hu, hs⟩ := ht
  exact ⟨hlo, ho, quarter hl hu hs, hd⟩

private theorem cast_pow {p a e b : ℕ} (h : powMod a e p = b) :
    (a : ZMod p) ^ e = (b : ZMod p) := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_def, h]

private theorem cast_neg_one {p a e : ℕ} (hp : 1 ≤ p) (h : powMod a e p = p - 1) :
    (a : ZMod p) ^ e = -1 := by
  rw [cast_pow h, Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]

private theorem seed_sign {p b s : ℕ} (hp : 1 ≤ p) (hs : s = 1)
    (h : powMod (3 * (2 * b + 1)) (p / 2) p = p - 1) :
    (3 * (2 * (b : ZMod p) ^ s + 1)) ^ (p / 2) = -1 := by
  rw [hs, pow_one]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using cast_neg_one hp h

/-- Multiplier: the least common multiple of the odd numbers below 500. -/
def root4 : ℕ :=
  1 + 8 * 5 ^ 400 * 10118893728482363857008068144946353611843 *
    (2860922746834095 * 10 ^ 200 +
     57007280759840008979803755227544098668149801523572 * 10 ^ 150 +
     64182586251450544659281179645049603620434611972034 * 10 ^ 100 +
     71707551328645063411605246579713424211068439899045 * 10 ^ 50 +
     34982024672866766487261506193164832836479959068625)

theorem certified4 : Certified root4 449 := by
  refine quarter_test (b := 3560) (by decide +kernel) ?_
  refine detects_from_quartic (e := 404) (t := 4) (D := 7)
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (Nat.odd_iff.mpr (by decide))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact cast_neg_one (a := 2) (by decide) (by decide +kernel)

/-- Multiplier: the least common multiple of numbers below 235 coprime to 6. -/
def root3 : ℕ :=
  1 + 2 ^ 500 * 60807658813739407 *
    (185403392560727400983642084795233494582902286057 * 10 ^ 50 +
     7962470147824542261934431596168338468589557226125)

def root5 : ℕ := 1 + 2 ^ 500 * 3 ^ 135 * 5 * 623 * 15593814507833

def root7 : ℕ := 1 + 2 ^ 500 * 3 ^ 135 * 7445 * 18390328892582278044205

def root11 : ℕ := 1 + 2 ^ 500 * 3 ^ 135 * 11 * 244085 * 437922882477577032265951

theorem certified3 : Certified root3 199 := by
  refine quarter_test (b := 1757) (by decide +kernel) ?_
  have hp : Nat.Prime 199 := by norm_num
  refine detects_from_index (e := 230) (ℓ := 3) (u := 1) (D := 11)
    (z := ((106 : ℕ) : ZMod 199)) hp (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (Nat.odd_iff.mpr (by decide))
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact cast_pow (a := 2) (by decide +kernel)
  · exact seed_sign (by decide) (by decide +kernel) (by decide +kernel)

theorem certified5 : Certified root5 31151 := by
  refine quarter_test (b := 1538) (by decide +kernel) ?_
  have hp : Nat.Prime 31151 := by primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 5, 7, 89] }])
  refine detects_from_index (e := 103) (ℓ := 5) (u := 1) (D := 623)
    (z := ((5699 : ℕ) : ZMod 31151)) hp (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (Nat.odd_iff.mpr (by decide))
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact cast_pow (a := 2) (by decide +kernel)
  · exact seed_sign (by decide) (by decide +kernel) (by decide +kernel)

theorem certified7 : Certified root7 104231 := by
  refine quarter_test (b := 1601) (by decide +kernel) ?_
  have hp : Nat.Prime 104231 := by primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 5, 7, 1489] },
      .lucas { root := 14, primeFactors := [2, 3, 31] }])
  refine detects_from_index (e := 96) (ℓ := 7) (u := 0) (D := 7445)
    (z := ((76231 : ℕ) : ZMod 104231)) hp (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (Nat.odd_iff.mpr (by decide))
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact cast_pow (a := 2) (by decide +kernel)
  · exact seed_sign (by decide) (by decide +kernel) (by decide +kernel)

theorem certified11 : Certified root11 59068571 := by
  refine quarter_test (b := 1627) (by decide +kernel) ?_
  have hp : Nat.Prime 59068571 := by primality (cert := .witnesses [
      .lucas { root := 6, primeFactors := [2, 5, 11, 48817] },
      .lucas { root := 5, primeFactors := [2, 3, 113] }])
  refine detects_from_index (e := 63) (ℓ := 11) (u := 1) (D := 244085)
    (z := ((16400033 : ℕ) : ZMod 59068571)) hp (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (Nat.odd_iff.mpr (by decide))
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact cast_pow (a := 2) (by decide +kernel)
  · exact seed_sign (by decide) (by decide +kernel) (by decide +kernel)

end Yamamura.Research.OddSquare.Cofactor
