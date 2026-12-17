module

public import Yamamura.Research.OddSquareReduction
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import all Yamamura.Research.OddSquareReduction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Detecting the first missing prime power in a second-band interval

A test may use a different prime and a different cofactor for every digit.
The number of digits to test at r^(a+1) is r-1, independently of a.
The distribution of the primes supplying these tests is a separate question.
-/

@[expose] public section
namespace Yamamura.Research.GrowingResidues

open OddSquare

/-- The prime works throughout the closed degree interval [lo,hi].
The cofactor d divides a common integer U. Normalizing the root of unity
allows d to have an arbitrary invertible residue modulo b. -/
structure Row (lo hi U b p : ℕ) (x : ZMod p) : Prop where
  prime : p.Prime
  large : 5 ≤ p
  band : ∃ e : ℕ, 0 < e ∧ 2*p^e ≤ lo ∧ hi < 3*p^e
  period : x ^ b = 1
  cofactor : ∃ d : ℕ, d ∣ U ∧ x ^ d = 2 ^ d

variable {lo hi U b p n m Y : ℕ} {x : ZMod p}

/-- If d is invertible modulo b no search for x is necessary. -/
theorem normalize {d u : ℕ} (hu : u * d ≡ 1 [MOD b])
    (hp : ((2 : ZMod p) ^ d) ^ b = 1) :
    (((2 : ZMod p) ^ d) ^ u) ^ b = 1 ∧
    (((2 : ZMod p) ^ d) ^ u) ^ d = (2 : ZMod p) ^ d := by
  constructor
  · rw [← pow_mul, mul_comm u, pow_mul, hp, one_pow]
  · rw [← pow_mul, pow_eq_pow_of_modEq hu hp, pow_one]

theorem Row.value (h : Row lo hi U b p x) (hn : 0 < n) (hd : U ∣ n - 1)
    {j : ℕ} (hj : n - 1 ≡ j [MOD b]) :
    (2 : ZMod p) ^ n = 2 * x ^ j := by
  obtain ⟨d, hdu, hx⟩ := h.cofactor
  obtain ⟨t, ht⟩ := hdu.trans hd
  have he : (2 : ZMod p) ^ (n-1) = x ^ (n-1) := by
    rw [ht, pow_mul, pow_mul, hx]
  calc
    _ = 2 * (2 : ZMod p) ^ (n-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    _ = _ := by rw [he, pow_eq_pow_of_modEq hj h.period]

/-- The zero digit always gives the square 9. -/
theorem Row.blind (h : Row lo hi U b p x) (hn : 0 < n) (hd : U ∣ n - 1)
    (hb : b ∣ n - 1) : IsSquare (3 * (2^n + 1) : ZMod p) := by
  rw [h.value hn hd (Nat.modEq_zero_iff_dvd.mpr hb), pow_zero]
  exact ⟨3, by ring⟩

/-- Only the r-1 possibilities at the first missing r-adic digit are required.
The first three binary digits of an odd square are automatic. -/
def Supply (lo hi U Y : ℕ) : Prop :=
  ∀ r a : ℕ, r.Prime → r^(a+1) ≤ Y → ¬ r^(a+1) ∣ 8 →
    ∀ j : ℕ, 0 < j → j < r →
      ∃ (p : ℕ) (x : ZMod p), Row lo hi U (r^(a+1)) p x ∧
        ¬ IsSquare (3 * (2 * x^(r^a*j) + 1) : ZMod p)

private theorem gap (h : ¬ bandLCM Y ∣ n) :
    ∃ r a j : ℕ, r.Prime ∧ r^(a+1) ≤ Y ∧ 0 < j ∧ j < r ∧
      n ≡ r^a * j [MOD r^(a+1)] ∧ ¬ r^(a+1) ∣ n := by
  have hex : ∃ r k : ℕ, r.Prime ∧ r^k ≤ Y ∧ ¬ r^k ∣ n := by
    by_contra! hc
    apply h
    apply Finset.lcm_dvd
    intro i hi
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r k hr hd
    exact hc r k hr ((Nat.le_of_dvd (Nat.succ_pos i) hd).trans (Finset.mem_range.mp hi))
  obtain ⟨r, k, hr, hY, hnd⟩ := hex
  have hn : n ≠ 0 := by rintro rfl; exact hnd (dvd_zero _)
  let a := n.factorization r
  have hak : a < k := lt_of_not_ge (fun hle => hnd ((hr.pow_dvd_iff_le_factorization hn).mpr hle))
  have ha : ¬ r^(a+1) ∣ n := by
    rw [hr.pow_dvd_iff_le_factorization hn]
    exact Nat.not_succ_le_self _
  obtain ⟨t, ht⟩ := (hr.pow_dvd_iff_le_factorization hn).mpr (le_refl a)
  have ht0 : t % r ≠ 0 := by
    intro hz
    apply ha
    rw [pow_succ, ht]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hz)
  refine ⟨r, a, t % r, hr, (Nat.pow_le_pow_right hr.pos hak).trans hY,
    Nat.pos_of_ne_zero ht0, Nat.mod_lt _ hr.pos, ?_, ha⟩
  rw [ht, pow_succ]
  exact (Nat.mod_modEq t r).symm.mul_left' (r^a)

private theorem odd_square_eight (h : m % 2 = 1) : 8 ∣ m^2 - 1 := by
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr h
  have ht := Nat.even_mul_succ_self k
  obtain ⟨j, hj⟩ := ht
  have he : m^2 = 4 * (k * (k+1)) + 1 := by rw [hk]; ring
  rw [he, hj]
  exact ⟨j, by omega⟩

theorem Supply.detect (hs : Supply lo hi U Y)
    (ho : m % 2 = 1) (hl : lo ≤ m^2) (hh : m^2 ≤ hi) (hu : U ∣ m^2 - 1)
    (hgap : ¬ bandLCM Y ∣ m^2 - 1) :
    ∃ p : ℕ, Detects m p := by
  obtain ⟨r, a, j, hr, hY, hj, hjr, hmod, hnd⟩ := gap hgap
  obtain ⟨p, x, row, hns⟩ := hs r a hr hY
    (fun h => hnd (h.trans (odd_square_eight ho))) j hj hjr
  obtain ⟨e, he, h₁, h₂⟩ := row.band
  refine ⟨p, row.prime, row.large, ⟨e, he, h₁.trans hl, hh.trans_lt h₂⟩, ?_⟩
  rw [row.value (pow_pos (by omega : 0 < m) 2) hu hmod]
  exact hns

theorem Supply.rigidity (hs : Supply lo hi U Y)
    (hm : Residual m) (hl : lo ≤ m^2) (hh : m^2 ≤ hi) (hu : U ∣ m^2 - 1) :
    bandLCM Y ∣ m^2 - 1 := by
  by_contra hgap
  obtain ⟨p, hp⟩ := hs.detect hm.2.1 hl hh hu hgap
  exact hm.2.2.2 p hp

theorem Supply.tower (hs : Supply lo hi U Y)
    (ho : m % 2 = 1) (hl : lo ≤ m^2) (hh : m^2 ≤ hi) (hu : U ∣ m^2 - 1)
    (hgap : ¬ bandLCM Y ∣ m^2 - 1) :
    ∃ p : ℕ, p.Prime ∧ ∀ a : ℕ,
      ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
      Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  obtain ⟨p, hp⟩ := hs.detect ho hl hh hu hgap
  exact ⟨p, hp.1, hp.tower ho⟩

/-- Six primes suffice for all four required prime powers in this interval.
The cofactors are 34, 514, 748, 428, 878 and 628. -/
def left : ℕ := 3 * 2^254
def right : ℕ := 101 * left / 100
def common : ℕ := 1417694555596

private def Hit (b j : ℕ) : Prop :=
  ∃ (p : ℕ) (x : ZMod p), Row left right common b p x ∧
    ¬ IsSquare (3 * (2 * x^j + 1) : ZMod p)

private theorem hit {b p j : ℕ} (e d c : ℕ)
    (hp : p.Prime) (hl : 5 ≤ p) (he : 0 < e)
    (h₁ : 2*p^e ≤ left) (h₂ : right < 3*p^e)
    (hd : d ∣ common) (hb : c^b % p = 1) (hx : c^d % p = 2^d % p)
    (ha : 3*(2*c^j+1) % p ≠ 0)
    (hn : (3*(2*c^j+1) % p)^(p/2) % p ≠ 1) : Hit b j := by
  let : Fact p.Prime := ⟨hp⟩
  have hb' := congrArg (fun a : ℕ => (a : ZMod p)) hb
  have hx' := congrArg (fun a : ℕ => (a : ZMod p)) hx
  simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hb' hx'
  refine ⟨p, c, ⟨hp, hl, ⟨e, he, h₁, h₂⟩, hb', ⟨d, hd, hx'⟩⟩, ?_⟩
  let A := 3*(2*c^j+1) % p
  have hA : (A : ZMod p) = 3 * (2 * (c : ZMod p)^j + 1) := by
    simp [A]
  have ha' : (A : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha) (Nat.mod_lt _ hp.pos)
  rw [← hA, ZMod.euler_criterion p ha']
  intro h
  apply hn
  rw [← Nat.cast_pow] at h
  simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem supply_nine : Supply left right common 9 := by
  intro r a hr hh h8 j hj hjr
  have hr' : r < 10 := by
    have he := Nat.pow_le_pow_right hr.pos (show 1 ≤ a+1 by omega)
    rw [pow_one] at he
    omega
  have ha : a < 4 := by
    by_contra! h
    have he := (Nat.pow_le_pow_left hr.two_le 4).trans
      (Nat.pow_le_pow_right hr.pos (show 4 ≤ a+1 by omega))
    omega
  have finite : ∀ r < 10, ∀ a < 4, r.Prime → r^(a+1) ≤ 9 → ¬ r^(a+1) ∣ 8 →
      (r = 3 ∧ a = 0) ∨ (r = 3 ∧ a = 1) ∨
      (r = 5 ∧ a = 0) ∨ (r = 7 ∧ a = 0) := by
    intro s hs k hk
    interval_cases s <;> interval_cases k <;> decide
  change Hit (r^(a+1)) (r^a*j)
  rcases finite r hr' a ha hr hh h8 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · interval_cases j
    · apply hit (p := 103) 38 34 46 (by norm_num) <;> decide +kernel
    · apply hit (p := 1543) 24 514 861 (by norm_num) <;> decide +kernel
  · interval_cases j <;> apply hit (p := 6733) 20 748 4639 (by norm_num) <;> decide +kernel
  · interval_cases j
    · apply hit (p := 4391) 21 878 1263 (by norm_num) <;> decide +kernel
    all_goals apply hit (p := 2141) 23 428 997 (by norm_num) <;> decide +kernel
  · interval_cases j <;> apply hit (p := 4397) 21 628 3480 (by norm_num) <;> decide +kernel

theorem nine_tower (ho : m % 2 = 1) (hl : left ≤ m^2) (hh : m^2 ≤ right)
    (hu : common ∣ m^2 - 1) (hgap : ¬ 2520 ∣ m^2 - 1) :
    ∃ p : ℕ, p.Prime ∧ ∀ a : ℕ,
      ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
      Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  apply supply_nine.tower ho hl hh hu
  rwa [show bandLCM 9 = 2520 by decide]

end Yamamura.Research.GrowingResidues
