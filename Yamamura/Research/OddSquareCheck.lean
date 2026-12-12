module

public import Yamamura.Research.OddSquareCriterion
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! # Checking packed prime-power witnesses for intervals of odd roots -/

@[expose] public section
namespace Yamamura.Research.OddSquare

/-- A prime larger than the factorial cutoff cannot divide the factorial.
Conversely a composite at most the square of the cutoff shares a factor with it. -/
def primeTest (p : ℕ) : Bool :=
  if p ≤ 16 then p.gcd 24 == 1
  else if p ≤ 169 then p.gcd 6227020800 == 1
  else p ≤ 10000 && p.gcd (Nat.factorial 100) == 1

private theorem primeTest_sound {p : ℕ} (hp : 5 ≤ p) (ht : primeTest p = true) : p.Prime := by
  suffices ∃ b, p ≤ b^2 ∧ p.gcd b.factorial = 1 by
    obtain ⟨b, hb, hg⟩ := this
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun j hj hle hd => ?_⟩
    have hjp : j*j ≤ p := Nat.le_sqrt.mp hle
    have hjb : j ≤ b := by nlinarith
    have := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < j) hjb)
    rw [hg, Nat.dvd_one] at this
    omega
  unfold primeTest at ht
  split at ht
  · exact ⟨4, by omega, by rw [show Nat.factorial 4 = 24 by decide]; exact beq_iff_eq.mp ht⟩
  split at ht
  · exact ⟨13, by omega, by rw [show Nat.factorial 13 = 6227020800 by decide]; exact beq_iff_eq.mp ht⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  exact ⟨100, ht⟩

def testRow (s code : ℕ) : Bool :=
  let p := code / 16
  let e := code % 16
  let n := s * s
  let a := 3 * (2 ^ (n % (p - 1)) % p + 1)
  primeTest p && 5 ≤ p && 0 < e && 2 * p^e ≤ n && n < 3 * p^e && a^(p/2) % p == p-1

theorem testRow_sound {s code : ℕ} (ht : testRow s code = true) :
    ∃ p ≤ 10000, Detects s p := by
  let p := code / 16
  let e := code % 16
  let a := 3 * (2 ^ (s ^ 2 % (p - 1)) % p + 1)
  simp only [testRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← pow_two] at ht
  obtain ⟨⟨⟨⟨⟨htp,h5⟩,he⟩,hl⟩,hu⟩,hv⟩ := ht
  have hp : p.Prime := primeTest_sound h5 htp
  have hb : p ≤ 10000 := by
    change primeTest p = true at htp
    unfold primeTest at htp
    split at htp
    · omega
    split at htp
    · omega
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp htp).1
  refine ⟨p, hb, hp, h5, ⟨e, he, hl, hu⟩, ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  change 5 ≤ p at h5
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hh : (a : ZMod p) ^ (p/2) = -1 := by
    change a ^ (p/2) % p = p - 1 at hv
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hv, Nat.cast_sub hp.one_lt.le,
      ZMod.natCast_self, Nat.cast_one, zero_sub]
  have ha : (a : ZMod p) = 3 * (2^(s^2)+1) := by
    simp only [a, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow,
      Nat.cast_one]
    rw [← pow_eq_pow_mod (s^2) (ZMod.pow_card_sub_one_eq_one h2)]
  rw [ha] at hh
  rintro ⟨x,hx⟩
  rw [hx, ← pow_two, ← pow_mul] at hh
  have hodd := hp.odd_of_ne_two (by omega)
  have hp2 := Nat.odd_iff.mp hodd
  rw [show 2*(p/2) = p-1 by omega] at hh
  by_cases h : x = 0
  · rw [h, zero_pow (by omega)] at hh
    exact one_ne_zero (neg_eq_zero.mp hh.symm)
  rw [ZMod.pow_card_sub_one_eq_one h] at hh
  exact h2 (by linear_combination hh)

/-- Each low 18-bit word stores 16*p+e for the largest remaining root. -/
def testMany (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, data => testRow (s+2*k) (data % 262144) && testMany s k (data / 262144)

def Covered (lo hi : ℕ) : Prop :=
  ∀ m, lo ≤ m → m < hi → m % 2 = 1 → ∃ p ≤ 10000, Detects m p

theorem block (s k data : ℕ) (ho : s % 2 = 1) (h : testMany s k data = true) :
    Covered s (s+2*k) := by
  induction k generalizing data with
  | zero => intro m hl hu; omega
  | succ k ih =>
    rw [testMany, Bool.and_eq_true] at h
    intro m hl hu hm
    by_cases ht : m < s+2*k
    · exact ih _ h.2 m hl ht hm
    rw [show m = s+2*k by omega]
    exact testRow_sound h.1

theorem join {a b c : ℕ} (h : Covered a b) (g : Covered b c) : Covered a c := by
  intro m hl hu ho
  by_cases hm : m < b
  · exact h m hl hm ho
  exact g m (by omega) hu ho

def Window (k : ℕ) : Prop :=
  ∀ m : ℕ, m % 2 = 1 → 6*2^k ≤ m^2 → m^2 < 7*2^k → ∃ p ≤ 10000, Detects m p

theorem window (k lo hi : ℕ) (ho : lo % 2 = 1)
    (hl : (lo-2)^2 < 6*2^k) (hu : 7*2^k ≤ hi^2) (h : Covered lo hi) : Window k := by
  intro m hm ha hb
  refine h m ?_ ?_ hm
  · by_contra! hlt
    have := Nat.pow_le_pow_left (show m ≤ lo-2 by omega) 2
    omega
  · by_contra! hge
    have := Nat.pow_le_pow_left hge 2
    omega

end Yamamura.Research.OddSquare
