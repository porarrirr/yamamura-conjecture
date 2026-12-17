module

public import Yamamura.Research.OddSquareCriterion
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-! # Second-band tests from fourth roots of unity -/

@[expose] public section
namespace Yamamura.Research.QuarticBandTwo

/-- A candidate becomes a witness only when a power lies in the second band. -/
structure Candidate (d p : ℕ) : Prop where
  prime : p.Prime
  large : 5 < p
  root : ((2 : ZMod p) ^ d) ^ 2 = -1
  six : ¬ IsSquare (6 : ZMod p)

private theorem root_of_dvd {d p : ℕ} (hdiv : p ∣ 4 ^ d + 1) :
    ((2 : ZMod p) ^ d) ^ 2 = -1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, show ((4 : ℕ) : ZMod p) = 2 ^ 2 by
    norm_num, pow_right_comm] at h
  exact eq_neg_of_add_eq_zero_left h

/-- For every index greater than one, 4^d+1 has a prime factor
at which six is a quadratic nonresidue. -/
theorem supply {d : ℕ} (hd : 1 < d) : ∃ p, Candidate d p := by
  have hm : (4 ^ d + 1) % 24 = 17 := by
    have h : 4 ^ d % 24 = 16 := by
      change 2 ≤ d at hd
      induction d, hd using Nat.le_induction with
      | base => decide
      | succ d _ ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [Nat.add_mod, h]
  have hj : jacobiSym 6 (4 ^ d + 1) = -1 := by
    rw [jacobiSym.mod_right 6 (Nat.odd_iff.mpr (by omega))]
    change jacobiSym 6 ((4 ^ d + 1) % 24) = -1
    rw [hm]
    norm_num
  obtain ⟨p, hp, hdiv, hjp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have hs : ¬ IsSquare (6 : ZMod p) := by
    simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hjp
  have hl : 5 < p := by
    by_contra! he
    have hmin := hp.two_le
    have hn : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    rcases (show p = 2 ∨ p = 3 ∨ p = 5 by omega) with rfl | rfl | rfl
    · exact hs ⟨0, by decide⟩
    · exact hs ⟨0, by decide⟩
    · exact hs ⟨1, by decide⟩
  exact ⟨p, hp, hl, root_of_dvd hdiv, hs⟩

/-- At a prime index the order is exactly 4q. In particular the same
prime cannot serve two different prime indices. -/
theorem exact_order {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hl : 5 < p)
    (hx : ((2 : ZMod p) ^ q) ^ 2 = -1) :
    orderOf (2 : ZMod p) = 4 * q := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro he
    apply h2
    calc
      (2 : ZMod p) = 1 + 1 := by norm_num
      _ = -1 + 1 := congrArg (· + 1) he.symm
      _ = 0 := neg_add_cancel 1
  have he : orderOf ((2 : ZMod p)^q) = 4 := by
    have hne : ((2 : ZMod p)^q)^2 ≠ 1 := by rw [hx]; exact hn
    have hfin : ((2 : ZMod p)^q)^4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hx, neg_sq, one_pow]
    exact orderOf_eq_prime_pow (p := 2) (n := 1) hne hfin
  have hd : orderOf (2 : ZMod p) ∣ 4 * q := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, ← he, pow_orderOf_eq_one]
  have hf : 4 ∣ orderOf (2 : ZMod p) := he ▸ orderOf_pow_dvd (x := (2 : ZMod p)) q
  obtain ⟨a, ha⟩ := hf
  rw [ha] at hd ⊢
  rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hd) with rfl | rfl
  · have hx := pow_orderOf_eq_one (2 : ZMod p)
    rw [ha] at hx
    have hz : ((15 : ℕ) : ZMod p) = 0 := by
      calc
        _ = (2 : ZMod p) ^ (4 * 1 : ℕ) - 1 := by norm_num
        _ = 0 := by rw [hx, sub_self]
    have h15 := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have ht : p ∣ 3 ∨ p ∣ 5 := hp.dvd_mul.mp h15
    exact False.elim (ht.elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  · rfl


/-- A prime index has a candidate in the progression 1 mod 4q. -/
theorem prime_supply {q : ℕ} (hq : q.Prime) :
    ∃ p, Candidate q p ∧ orderOf (2 : ZMod p) = 4 * q ∧ 4 * q ∣ p - 1 := by
  obtain ⟨p, h⟩ := supply hq.one_lt
  have he := exact_order hq h.prime h.large h.root
  let : Fact p.Prime := ⟨h.prime⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := h.large; omega)
  exact ⟨p, h, he, he ▸ ZMod.orderOf_dvd_card_sub_one hn⟩

/-- Small factors can be certified without running a primality test on N.
Every prime factor of N must itself be 1 mod 4q. -/
theorem certify {q N : ℕ} (hq : q.Prime) (hlo : 5 < N) (hcop : N.Coprime 30)
    (hsize : N < (4 * q + 1)^2) (hd : N ∣ 4 ^ q + 1)
    (hres : N % 24 = 13 ∨ N % 24 = 17) : Candidate q N := by
  have hp : N.Prime := by
    by_contra hc
    have hle := Nat.minFac_sq_le_self (by omega : 0 < N) hc
    let r := N.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega : N ≠ 1)
    have hrN : r ∣ N := Nat.minFac_dvd N
    have hl : 5 < r := by
      by_contra! hsmall
      have hn : r ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hr)
      have htwo := hr.two_le
      have h30 : r ∣ 30 := by
        rcases (show r = 2 ∨ r = 3 ∨ r = 5 by omega) with h | h | h <;> rw [h] <;> decide
      have h := Nat.dvd_gcd hrN h30
      rw [hcop.gcd_eq_one, Nat.dvd_one] at h
      omega
    have he := exact_order hq hr hl (root_of_dvd (hrN.trans hd))
    let : Fact r.Prime := ⟨hr⟩
    have h2 : (2 : ZMod r) ≠ 0 := by
      change ((2 : ℕ) : ZMod r) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hdiv := ZMod.orderOf_dvd_card_sub_one h2
    rw [he] at hdiv
    have ht := Nat.le_of_dvd (by omega : 0 < r - 1) hdiv
    have hu := Nat.pow_le_pow_left (show 4 * q + 1 ≤ r by omega) 2
    exact (not_le_of_gt hsize) (hu.trans hle)
  refine ⟨hp, hlo, root_of_dvd hd, ?_⟩
  have hj : jacobiSym 6 N = -1 := by
    rw [jacobiSym.mod_right 6 (Nat.odd_iff.mpr (by omega))]
    change jacobiSym 6 (N % 24) = -1
    rcases hres with h | h <;> rw [h] <;> norm_num
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj

/-- For an odd square exponent the fourth-root branch has square class six. -/
theorem fourth {p n k : ℕ} [Fact p.Prime] (hn : n = 4 * k + 1)
    (hx : ((2 : ZMod p) ^ n) ^ 2 = -1) (hs : ¬ IsSquare (6 : ZMod p)) :
    ¬ IsSquare (3 * (2 ^ n + 1) : ZMod p) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hs ⟨0, by rw [show (6 : ZMod p) = 3 * 2 by norm_num, h, mul_zero, mul_zero]⟩
  have he : (2 ^ n + 1 : ZMod p)^2 = (2 * (2 ^ k)^2)^2 := by
    calc
      _ = (2 ^ n : ZMod p)^2 + 2 * 2 ^ n + 1 := by ring
      _ = 2 * (2 : ZMod p) ^ n := by rw [hx]; ring
      _ = _ := by rw [hn]; ring
  have hw : ∃ z : ZMod p, z ≠ 0 ∧ 3 * (2 ^ n + 1) = 6 * (z * z) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with ha | ha
    · exact ⟨2 ^ k, pow_ne_zero _ h2, by rw [ha]; ring⟩
    · refine ⟨2 ^ n * 2 ^ k, mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h2), ?_⟩
      rw [ha, ← pow_two, mul_pow, hx]
      ring
  obtain ⟨z, hz, hw⟩ := hw
  rintro ⟨r, hr⟩
  exact hs ⟨r / z, by rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hz hz), ← hr, hw]⟩

theorem Candidate.detects {d m p e : ℕ} (h : Candidate d p)
    (ho : m % 2 = 1) (hd : d ∣ m ^ 2) (he : 0 < e)
    (hl : 2 * p ^ e ≤ m ^ 2) (hu : m ^ 2 < 3 * p ^ e) : OddSquare.Detects m p := by
  let : Fact p.Prime := ⟨h.prime⟩
  obtain ⟨u, hu'⟩ := Nat.odd_iff.mpr ho
  have hm : m ^ 2 = 4 * (u*u+u) + 1 := by rw [hu']; ring
  refine ⟨h.prime, h.large.le, ⟨e, he, hl, hu⟩, fourth hm ?_ h.six⟩
  obtain ⟨r, hr⟩ := hd
  have hor : Odd r := by
    by_contra hne
    obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp hne
    have : m ^ 2 = d*s+d*s := by rw [hr, hs, mul_add]
    omega
  rw [hr, pow_mul, pow_right_comm, h.root, hor.neg_one_pow]

/-- A universal detection statement with just one unresolved interval
condition per candidate. The same candidate works for every such m. -/
theorem family {q : ℕ} (hq : q.Prime) :
    ∃ p, p.Prime ∧ orderOf (2 : ZMod p) = 4 * q ∧ 4 * q ∣ p - 1 ∧
      ∀ m e : ℕ, m % 2 = 1 → q ∣ m ^ 2 → 0 < e →
        2 * p ^ e ≤ m ^ 2 → m ^ 2 < 3 * p ^ e → ∀ a : ℕ,
        ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
        Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  obtain ⟨p, h, he, hd⟩ := prime_supply hq
  exact ⟨p, h.prime, he, hd, fun _ _ ho hq' he' hl hu =>
    (h.detects ho hq' he' hl hu).tower ho⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- A prime root in the first dyadic window beyond the checked prefix. -/
theorem beyond :
    Nat.Prime 1284739 ∧ OddSquare.ThirdQuarter 1284739 ∧
    OddSquare.Detects 1284739 574514724977 := by
  have hq : Nat.Prime 1284739 := by norm_num
  have hd : 574514724977 ∣ 4 ^ 1284739 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    reduce_mod_char
  have h := certify hq (by decide : 5 < 574514724977) (by decide) (by decide) hd (by decide)
  exact ⟨hq, by unfold OddSquare.ThirdQuarter; decide,
    h.detects (by decide) (by decide) (by decide : 0 < 1) (by decide) (by decide)⟩

/-- This also covers the original prime root at a = 0. -/
theorem beyond_tower (a : ℕ) :
    ¬ IsSquare (truncatedLog ((1284739 * 574514724977 ^ a)^2)).discr ∧
    Nonempty ((truncatedLog ((1284739 * 574514724977 ^ a)^2)).Gal ≃*
      Equiv.Perm (Fin ((1284739 * 574514724977 ^ a)^2))) :=
  beyond.2.2.tower (by decide) a

/-- The mixed degree from the binary valuation calculation uses d = 45.
No large sign matrix is needed for its Galois group alone. -/
theorem mixed (a : ℕ) :
    ¬ IsSquare (truncatedLog (((3^24 * 5^63) * 181^a)^2)).discr ∧
    Nonempty ((truncatedLog (((3^24 * 5^63) * 181^a)^2)).Gal ≃*
      Equiv.Perm (Fin (((3^24 * 5^63) * 181^a)^2))) := by
  have hs : ¬ IsSquare (6 : ZMod 181) := by
    have hj : jacobiSym 6 181 = -1 := by norm_num
    simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  have hc : Candidate 45 181 :=
    ⟨by norm_num, by decide, root_of_dvd (by decide), hs⟩
  have hd : OddSquare.Detects (3^24 * 5^63) 181 :=
    hc.detects (by decide) (by decide) (by decide : 0 < 49) (by decide) (by decide)
  exact hd.tower (by decide) a

end Yamamura.Research.QuarticBandTwo
