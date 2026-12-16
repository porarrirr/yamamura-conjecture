module

public import Yamamura.Research.OddSquareReduction
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import all Yamamura.Research.OddSquareReduction

/-! # Detecting the first nonzero base-r digit of m² - 1

For a fixed digit position and value, each test uses a squarefree cofactor b.
The power and the sign are checked before testing b for divisibility. Tests
can share cofactor primes. The last theorem is conditional on finite sets
of tests, with their required sizes specified in `Supply`.
-/

public section
namespace Yamamura.Research.OddSquare.OneShift

open Finset

/-- At an odd prime r we can take p - 1 = r^(i+1) b. For r = 2 the
quartic test uses p - 1 = 2^(i+2) b. Only the power identity is needed. -/
structure Test (m r i s p b : ℕ) : Prop where
  prime : p.Prime
  large : 5 ≤ p
  band : ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e
  free : Squarefree b
  cop : r.Coprime b
  digit : b % r = s
  power : ((2 : ZMod p) ^ (r^i * b)) ^ r = 1
  sign : ¬ IsSquare (3 * (2 * 2 ^ (r^i * b) + 1) : ZMod p)

/-- Matching the digit forces the quotient after cofactor removal to
be 1 modulo r. This calculation also allows b to exceed r. -/
theorem Test.detects {m r i s p b x : ℕ} (h : Test m r i s p b)
    (hm : 0 < m) (hx : m^2 - 1 = r^i * x) (hs : x % r = s)
    (hb : b ∣ m^2 - 1) : Detects m p := by
  rw [hx] at hb
  obtain ⟨j, rfl⟩ := (h.cop.symm.pow_right i).dvd_of_dvd_mul_left hb
  have hmod : b*j ≡ b*1 [MOD r] := by
    rw [mul_one]
    exact hs.trans h.digit.symm
  have hj : j ≡ 1 [MOD r] := hmod.cancel_left_of_coprime h.cop
  have he : m^2 = 1 + r^i*b*j := by
    rw [mul_assoc, ← hx, Nat.add_sub_of_le (show 1 ≤ m^2 from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hm.ne'))]
  have hz : (2 : ZMod p)^(m^2) = 2 * 2^(r^i*b) := by
    rw [he, pow_add, pow_one, pow_mul, pow_eq_pow_mod j h.power,
      show j % r = 1 % r from hj, ← pow_eq_pow_mod 1 h.power, pow_one]
  exact ⟨h.prime, h.large, h.band, by rw [hz]; exact h.sign⟩

/-- Each missing prime pays once for every test using it. -/
def missing (m : ℕ) (P : Finset ℕ) (b : ℕ → ℕ) : Finset ℕ :=
  (P.biUnion fun p => (b p).primeFactors).filter fun q => ¬ q ∣ m^2 - 1

def incidence (P : Finset ℕ) (b : ℕ → ℕ) (q : ℕ) : Finset ℕ :=
  P.filter fun p => q ∣ b p

/-- The size condition uses the incidence sum, without an independence
assumption on the prime factors or any test with exponent m². -/
def Supply (m r i s R : ℕ) : Prop :=
  ∃ (P : Finset ℕ) (b : ℕ → ℕ), (∀ p ∈ P, Test m r i s p (b p)) ∧
    R + (∑ q ∈ missing m P b, (incidence P b q).card) ≤ P.card

theorem Supply.many {m r i s x R : ℕ} (h : Supply m r i s R)
    (hm : 0 < m) (hx : m^2 - 1 = r^i * x) (hs : x % r = s) :
    ∃ S : Finset ℕ, R ≤ S.card ∧ ∀ p ∈ S, Detects m p := by
  obtain ⟨P, b, ht, hsize⟩ := h
  let U := (missing m P b).biUnion (incidence P b)
  refine ⟨P \ U, ?_, ?_⟩
  · have hU : U.card ≤ ∑ q ∈ missing m P b, (incidence P b q).card :=
      card_biUnion_le
    have : P.card ≤ (P \ U).card + U.card := card_le_card_sdiff_add_card
    omega
  · intro p hp
    obtain ⟨hp, hgood⟩ := mem_sdiff.mp hp
    apply (ht p hp).detects hm hx hs
    by_cases hzero : m^2 - 1 = 0
    · rw [hzero]
      exact dvd_zero _
    rw [← Nat.prod_primeFactors_of_squarefree (ht p hp).free,
      Nat.prod_primeFactors_dvd_iff hzero]
    intro q hq
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, ?_, hzero⟩
    by_contra hmiss
    exact hgood (mem_biUnion.mpr ⟨q,
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, hp, hq⟩, hmiss⟩,
      mem_filter.mpr ⟨hp, Nat.dvd_of_mem_primeFactors hq⟩⟩)

/-- Starting from any known divisibility (e.g. 8 for odd square degrees),
either the next k levels all vanish or one gets at least R distinct witnesses. -/
theorem rigidity {m r j k R : ℕ} (hm : 0 < m) (hr : 1 < r)
    (hstart : r^j ∣ m^2 - 1)
    (h : ∀ i, j ≤ i → i < j+k → ∀ s, 0 < s → s < r → Supply m r i s R) :
    r^(j+k) ∣ m^2 - 1 ∨ ∃ S : Finset ℕ, R ≤ S.card ∧ ∀ p ∈ S, Detects m p := by
  induction k with
  | zero => exact Or.inl hstart
  | succ k ih =>
    rcases ih (fun i hi hu => h i hi (by omega)) with hd | hw
    · obtain ⟨x, hx⟩ := hd
      by_cases hs : x % r = 0
      · left
        rw [← Nat.add_assoc, pow_succ, hx]
        exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hs)
      right
      exact (h (j+k) (by omega) (by omega) (x % r) (by omega)
        (Nat.mod_lt _ (by omega))).many hm hx rfl
    · exact Or.inr hw

/-- No finite supply is assumed to exist for all residual roots. -/
theorem residual_dvd {m r j k : ℕ} (hm : Residual m) (hr : 1 < r)
    (hstart : r^j ∣ m^2 - 1)
    (h : ∀ i, j ≤ i → i < j+k → ∀ s, 0 < s → s < r → Supply m r i s 1) :
    r^(j+k) ∣ m^2 - 1 := by
  rcases rigidity (by have := hm.1; omega) hr hstart h with hd | ⟨S, hS, hall⟩
  · exact hd
  obtain ⟨p, hp⟩ := card_pos.mp hS
  exact (hm.2.2.2 p (hall p hp)).elim

end Yamamura.Research.OddSquare.OneShift
