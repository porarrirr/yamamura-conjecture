module

public import Yamamura.Research.OddSquareCriterion
import all Yamamura.Research.OddSquareCriterion
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! # Successive divisibility forced by the absence of a second-band witness

Start at 8 for every odd square n. When U divides n-1, a row for
each possible nonzero value of (n-1)/U modulo r forces U*r.
The endpoint H of the degree interval is excluded.
-/

@[expose] public section
namespace Yamamura.Research.ForcedBandInterval

open OddSquare

def Hit (A H U r j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ (∃ e : ℕ, 0 < e ∧ 2*p^e ≤ A ∧ H ≤ 3*p^e) ∧
    ((2 : ZMod p)^U)^r = 1 ∧
    ¬ IsSquare (3 * (2 * ((2 : ZMod p)^U)^j + 1))

def Covers (A H U r : ℕ) : Prop :=
  0 < r ∧ ∀ j : ℕ, 0 < j → j < r →
    (∃ a : ℕ, a < r ∧ 1 + U*j ≡ a^2 [MOD r]) → Hit A H U r j

inductive Forced (A H : ℕ) : ℕ → Prop
  | start : Forced A H 8
  | step {U r : ℕ} : Forced A H U → Covers A H U r → Forced A H (U*r)

variable {A H U r j m : ℕ}

theorem Covers.extend (hc : Covers A H U r)
    (ho : m % 2 = 1) (hl : A ≤ m^2) (hh : m^2 < H)
    (hn : ∀ p, ¬ Detects m p) (hu : U ∣ m^2 - 1) : U*r ∣ m^2 - 1 := by
  obtain ⟨t, ht⟩ := hu
  have hm : m^2 = 1 + U*t := by
    have := Nat.pow_le_pow_left (show 1 ≤ m by omega) 2
    omega
  by_cases hz : t % r = 0
  · rw [ht]
    exact Nat.mul_dvd_mul_left U (Nat.dvd_of_mod_eq_zero hz)
  have hj : 1 + U*(t%r) ≡ (m%r)^2 [MOD r] := calc
    _ ≡ 1 + U*t [MOD r] := ((Nat.mod_modEq t r).mul_left U).add_left 1
    _ ≡ m^2 [MOD r] := by rw [hm]
    _ ≡ (m%r)^2 [MOD r] := ((Nat.mod_modEq m r).pow 2).symm
  obtain ⟨p, hp, h5, ⟨e, he, h₁, h₂⟩, hperiod, hns⟩ :=
    hc.2 _ (Nat.pos_of_ne_zero hz) (Nat.mod_lt _ hc.1) ⟨_, Nat.mod_lt _ hc.1, hj⟩
  exfalso
  apply hn p
  refine ⟨hp, h5, ⟨e, he, h₁.trans hl, hh.trans_le h₂⟩, ?_⟩
  rw [hm, pow_add, pow_one, pow_mul, pow_eq_pow_of_modEq (Nat.mod_modEq t r).symm hperiod]
  exact hns

theorem Forced.dvd (h : Forced A H U)
    (ho : m % 2 = 1) (hl : A ≤ m^2) (hh : m^2 < H)
    (hn : ∀ p, ¬ Detects m p) : U ∣ m^2 - 1 := by
  induction h with
  | start =>
    obtain ⟨k, hk⟩ := Nat.odd_iff.mpr ho
    obtain ⟨a, ha⟩ := Nat.even_mul_succ_self k
    have he : m^2 = 4 * (k * (k+1)) + 1 := by rw [hk]; ring
    rw [he, ha]
    exact ⟨a, by omega⟩
  | step _ hc ih => exact hc.extend ho hl hh hn ih

theorem Forced.detect (h : Forced A H U) (hend : H ≤ U)
    (hm : 3 ≤ m) (ho : m % 2 = 1) (hl : A ≤ m^2) (hh : m^2 < H) :
    ∃ p, Detects m p := by
  by_contra! hn
  have := Nat.pow_le_pow_left hm 2
  have := Nat.le_of_dvd (by omega : 0 < m^2-1) (h.dvd ho hl hh hn)
  omega

theorem Forced.tower (h : Forced A H U) (hend : H ≤ U)
    (hm : 3 ≤ m) (ho : m % 2 = 1) (hl : A ≤ m^2) (hh : m^2 < H) :
    ∃ p : ℕ, p.Prime ∧ ∀ i : ℕ,
      ¬ IsSquare (truncatedLog ((m*p^i)^2)).discr ∧
      Nonempty ((truncatedLog ((m*p^i)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^i)^2))) := by
  obtain ⟨p, hp⟩ := h.detect hend hm ho hl hh
  exact ⟨p, hp.1, hp.tower ho⟩

/-- Filling the one outstanding quarter gives the entire dyadic interval. -/
theorem Forced.dyadic {k : ℕ} (h : Forced (6*2^k) (7*2^k) U) (hend : 7*2^k ≤ U)
    (hm : 3 ≤ m) (ho : m % 2 = 1)
    (hl : 2^(k+2) ≤ m^2) (hh : m^2 < 2^(k+2+1)) :
    ¬ IsSquare (truncatedLog (m^2)).discr ∧
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  suffices hd : ¬ IsSquare (truncatedLog (m^2)).discr from ⟨hd, (galois_iff hm).mpr hd⟩
  by_cases hq : ThirdQuarter m
  · unfold ThirdQuarter at hq
    rw [Nat.log_eq_of_pow_le_of_lt_pow hl hh, Nat.add_sub_cancel] at hq
    have hpos : 0 < 2^k := Nat.pow_pos (by decide)
    have h₁ : 6 * 2^k ≤ m^2 := (Nat.le_div_iff_mul_le hpos).mp hq.ge
    have h₂ : m^2 < 7 * 2^k := (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
    obtain ⟨p, hp⟩ := h.detect hend hm ho h₁ h₂
    exact hp.nonsquare ho
  · exact outside hm ho hq

private theorem hit {p : ℕ} (e : ℕ)
    (hp : p.Prime) (h5 : 5 ≤ p) (he : 0 < e)
    (h₁ : 2*p^e ≤ A) (h₂ : H ≤ 3*p^e)
    (hb : (2^U)^r % p = 1)
    (ha : 3*(2*(2^U)^j+1) % p ≠ 0)
    (hn : (3*(2*(2^U)^j+1) % p)^(p/2) % p ≠ 1) : Hit A H U r j := by
  let : Fact p.Prime := ⟨hp⟩
  have hb' := congrArg (fun a : ℕ => (a : ZMod p)) hb
  simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hb'
  refine ⟨p, hp, h5, ⟨e, he, h₁, h₂⟩, hb', ?_⟩
  let a := 3*(2*(2^U)^j+1) % p
  have hval : (a : ZMod p) = 3 * (2 * ((2 : ZMod p)^U)^j + 1) := by simp [a]
  have hne : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha) (Nat.mod_lt _ hp.pos)
  rw [← hval, ZMod.euler_criterion p hne]
  intro h
  apply hn
  rw [← Nat.cast_pow] at h
  simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val h

/- The first three steps of the 625-step certificate. The remaining
steps are checked separately by the integer verifier in this directory. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem seed : Forced (6*2^6523) (7*2^6523) 144 := by
  have h₂ : Covers (6*2^6523) (7*2^6523) 8 2 := by
    refine ⟨by decide, ?_⟩
    intro j hj hlt _
    have : j = 1 := by omega
    subst j
    apply hit (p := 257) 815 (by norm_num) <;> decide +kernel
  have h₃ : Covers (6*2^6523) (7*2^6523) 16 3 := by
    refine ⟨by decide, ?_⟩
    intro j hj hlt ha
    interval_cases j
    · obtain ⟨a, ha, he⟩ := ha
      interval_cases a <;> exfalso <;> revert he <;> decide
    · apply hit (p := 7) 2324 (by norm_num) <;> decide +kernel
  have h₉ : Covers (6*2^6523) (7*2^6523) 48 3 := by
    refine ⟨by decide, ?_⟩
    intro j hj hlt _
    interval_cases j <;> apply hit (p := 109) 964 (by norm_num) <;> decide +kernel
  exact ((Forced.start.step h₂).step h₃).step h₉

end Yamamura.Research.ForcedBandInterval
