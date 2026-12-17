module

public import Yamamura.Research.OddSquareCriterion
import Mathlib.NumberTheory.LegendreSymbol.Basic
import all Yamamura.Research.EffectiveGrhNonsquareFinite

/-! # Checking a sequence of lifts of surviving square degrees

The supplied lists need only contain all possible survivors.  Each lift
can discard a degree residue using either a nonsquare modulo the lifting
prime or a second-band sign whose period divides the new modulus.
-/

public section
namespace Yamamura.Research.OddSquare.Lift

open EffectiveGrhNonsquareFinite

private def bound (p : ℕ) : ℕ :=
  if p > 2800 then 2800 else if p > 53 then 53 else if p > 8 then 8
  else if p > 3 then 3 else 2

private def prime (p : ℕ) : Bool :=
  3 ≤ p && p ≤ (bound p)^2 && p < 2^24 && p.gcd (bound p).factorial == 1

private theorem prime_sound {p : ℕ} (h : prime p = true) :
    p.Prime ∧ 3 ≤ p ∧ p < 2^24 := by
  simp only [prime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h3, hb⟩, hu⟩, hg⟩ := h
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega, fun j hj hle hd => ?_⟩, h3, hu⟩
  have hjb : j ≤ bound p := by
    have : j * j ≤ p := Nat.le_sqrt.mp hle
    nlinarith
  have := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < j) hjb)
  rw [hg, Nat.dvd_one] at this
  omega

private def power (p a e : ℕ) := powModFuel 24 a e p 1 % p

private theorem cast_power {p a e : ℕ} (he : e < 2^24) :
    (power p a e : ZMod p) = (a : ZMod p)^e := by
  rw [power, powModFuel_eq _ _ _ _ _ he, one_mul, ZMod.natCast_mod, Nat.cast_pow]

private def negative (p a : ℕ) : Bool := power p a (p/2) == p-1

private theorem negative_sound {p a : ℕ} (hp : prime p = true)
    (ha : negative p a = true) : ¬ IsSquare (a : ZMod p) := by
  obtain ⟨hp, h3, hu⟩ := prime_sound hp
  let : Fact p.Prime := ⟨hp⟩
  have he : (a : ZMod p)^(p/2) = -1 := by
    have h : power p a (p/2) = p-1 := beq_iff_eq.mp ha
    rw [← cast_power (by omega : p/2 < 2^24), h, Nat.cast_sub hp.one_lt.le,
      ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hn : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : p/2 ≠ 0)] at he
    exact one_ne_zero (neg_eq_zero.mp he.symm)
  intro hs
  have h1 := (ZMod.euler_criterion p hn).mp hs
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_ofNat]
    linear_combination he - h1
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
    ((ZMod.natCast_eq_zero_iff 2 p).mp h2)

private def expTwo (p n : ℕ) : ℕ := power p 2 (n % (p-1))

private theorem expTwo_cast {p : ℕ} (h : prime p = true) (n : ℕ) :
    (expTwo p n : ZMod p) = 2^n := by
  obtain ⟨hp, h3, hu⟩ := prime_sound h
  let : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hlt : n % (p-1) < 2^24 :=
    lt_trans (Nat.mod_lt _ (show 0 < p-1 by omega)) (by omega)
  rw [expTwo, cast_power hlt, Nat.cast_ofNat, ← pow_eq_pow_mod n
    (ZMod.pow_card_sub_one_eq_one hn)]

private def valid (lo hi u : ℕ) (w : ℕ × ℕ) : Bool :=
  let (p, e) := w
  prime p && 5 ≤ p && 0 < e && 2*p^e ≤ lo && hi ≤ 3*p^e && expTwo p u == 1

private def cuts (a : ℕ) (w : ℕ × ℕ) : Bool :=
  negative w.1 (3 * (expTwo w.1 a + 1))

private theorem detects {m lo hi u : ℕ} {w : ℕ × ℕ} (hl : lo ≤ m^2) (hu : m^2 < hi)
    (hv : valid lo hi u w = true) (hc : cuts (m^2 % u) w = true) : Detects m w.1 := by
  obtain ⟨p,e⟩ := w
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨hp,h5⟩,he⟩,ha⟩,hb⟩,hz⟩ := hv
  refine ⟨(prime_sound hp).1, h5, ⟨e, he, le_trans ha hl, lt_of_lt_of_le hu hb⟩, ?_⟩
  have hpow : (2 : ZMod p)^u = 1 := by rw [← expTwo_cast hp, hz, Nat.cast_one]
  have hns := negative_sound (a := 3*(expTwo p (m^2 % u)+1)) hp hc
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, expTwo_cast hp,
    ← pow_eq_pow_mod (m^2) hpow] at hns
  exact hns

/-- The radix, the (prime, exponent) pairs and the next list of residues. -/
abbrev Step := ℕ × List (ℕ × ℕ) × List ℕ

private def next (lo hi t : ℕ) (S : List ℕ) (w : Step) : Bool :=
  let (r, rows, out) := w
  (r == 2 || prime r) && rows.all (valid lo hi (t*r)) &&
    S.all fun a => (List.range r).all fun j =>
      let b := a + t*j
      out.contains b || (r != 2 && negative r b) || rows.any (cuts b)

private theorem next_sound {m lo hi t r : ℕ} {S out : List ℕ} {rows : List (ℕ × ℕ)}
    (hl : lo ≤ m^2) (hu : m^2 < hi) (hno : ∀ p, ¬ Detects m p) (hs : m^2 % t ∈ S)
    (h : next lo hi t S (r,rows,out) = true) : m^2 % (t*r) ∈ out := by
  simp only [next, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq, bne_iff_ne, List.contains_iff_mem, List.any_eq_true] at h
  obtain ⟨⟨hr,hvalid⟩,hcheck⟩ := h
  have hr0 : 0 < r := by
    rcases hr with h | h
    · omega
    · have := (prime_sound h).2.1
      omega
  have hstep := hcheck _ hs _ (Nat.mod_lt (m^2 / t) hr0)
  rw [← Nat.mod_mul] at hstep
  rcases hstep with (hok | ⟨hne,hneg⟩) | ⟨w,hw,hcut⟩
  · exact hok
  · apply False.elim
    apply negative_sound (hr.resolve_left hne) hneg
    have he : ((m^2 % (t*r) : ℕ) : ZMod r) = (m : ZMod r)^2 := by
      rw [← ZMod.natCast_mod (m^2 % (t*r)), Nat.mod_mul_left_mod, ZMod.natCast_mod,
        Nat.cast_pow]
    rw [he, pow_two]
    exact ⟨_, rfl⟩
  · exact (hno _ (detects hl hu (hvalid w hw) hcut)).elim

/-- Each block begins and ends with the singleton residue 1. -/
def check (lo hi stop t : ℕ) (S : List ℕ) : List Step → Bool
  | [] => t == stop && S == [1]
  | w :: rest => next lo hi t S w && check lo hi stop (t*w.1) w.2.2 rest

private theorem check_sound {m lo hi stop : ℕ} (hl : lo ≤ m^2) (hu : m^2 < hi)
    (hno : ∀ p, ¬ Detects m p) (steps : List Step)
    {t : ℕ} {S : List ℕ} (hs : m^2 % t ∈ S)
    (h : check lo hi stop t S steps = true) : m^2 % stop = 1 := by
  induction steps generalizing t S with
  | nil =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2] at hs
    simpa using hs
  | cons w rest ih =>
    obtain ⟨r,rows,out⟩ := w
    rw [check, Bool.and_eq_true] at h
    exact ih (next_sound hl hu hno hs h.1) h.2

theorem transfer {m lo hi t stop : ℕ} (hl : lo ≤ m^2) (hu : m^2 < hi)
    (hno : ∀ p, ¬ Detects m p) (hs : m^2 % t = 1) (steps : List Step)
    (h : check lo hi stop t [1] steps = true) : m^2 % stop = 1 :=
  check_sound hl hu hno steps (S := [1]) (by simpa using hs) h

end Yamamura.Research.OddSquare.Lift
