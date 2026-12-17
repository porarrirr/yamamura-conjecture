module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # An even base and an odd exponent

The descent works for every positive even base. For a shift with odd
part a prime power, a coprimality condition makes the resulting odd
valuation primitive.
-/

public section
namespace Yamamura.Research.EvenBaseDescent

/-- The Pell equation (x+1)v² − xu² = 1 cannot have even u.
Multiplication by the inverse of the unit 2x+1+2√(x(x+1))
preserves parity and strictly decreases |u|. -/
private theorem descent (x : ℤ) (hx : 1 ≤ x) (u v : ℕ) (he : u % 2 = 0)
    (h : (x+1)*(v:ℤ)^2 = x*(u:ℤ)^2 + 1) : False := by
  induction u using Nat.strong_induction_on generalizing v with
  | ind u ih =>
    have hv : 0 < (v:ℤ) := by
      by_contra! hle
      rw [show (v:ℤ) = 0 by omega] at h
      nlinarith [mul_nonneg (by omega : 0 ≤ x) (sq_nonneg (u:ℤ))]
    have hu : (1:ℤ) < u := by
      by_contra! hle
      rw [show (u:ℤ) = 0 by omega] at h
      have hv' : 0 ≤ (v:ℤ)^2 - 1 := by nlinarith
      nlinarith [mul_nonneg (by omega : 0 ≤ x+1) hv']
    have hl : (v:ℤ) < u := by
      by_contra! hle
      have hv' : 0 ≤ (v:ℤ)^2 - (u:ℤ)^2 := by nlinarith
      nlinarith [mul_nonneg (by omega : 0 ≤ x+1) hv']
    have hr : x*u < (x+1)*v := by
      by_contra! hle
      have hmul := mul_le_mul hle hl.le hv.le (by positivity)
      nlinarith
    let w : ℤ := (2*x+1)*u - 2*(x+1)*v
    let z : ℤ := (2*x+1)*v - 2*x*u
    have hw : w.natAbs < u := by
      have h₁ : -(u:ℤ) < w := by
        unfold w
        nlinarith [mul_pos (by omega : 0 < x+1) (sub_pos.mpr hl)]
      have h₂ : w < (u:ℤ) := by unfold w; linarith
      omega
    have hw' : w.natAbs % 2 = 0 := by
      have : w = 2 * (x * u - (x+1)*v) + u := by unfold w; ring
      omega
    apply ih w.natAbs hw z.natAbs hw'
    rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]
    unfold w z
    linear_combination h

/-- In particular the statement does not require d to be prime. -/
theorem quotient {x d c : ℕ} (hx : 0 < x) (he : Even x) (ho : Odd d)
    (hd : 1 < d) (hc : x^d + 1 = (x+1)*c) : ¬ IsSquare c := by
  rintro ⟨v, rfl⟩
  obtain ⟨k, rfl⟩ := ho
  apply descent x (by omega) (x^k) v
    (Nat.even_iff.mp (he.pow_of_ne_zero (by omega)))
  have hs : (x+1)*v^2 = x*(x^k)^2 + 1 := by
    rw [← pow_mul, mul_comm k 2, ← pow_succ', hc, pow_two]
  exact_mod_cast hs

/-- If a prime divides the denominator as well as the quotient, it divides d. -/
private theorem overlap {x d c r : ℕ} (ho : Odd d)
    (hc : x^d + 1 = (x+1)*c) (ha : r ∣ x+1) (hb : r ∣ c) : r ∣ d := by
  have hg : (∑ i ∈ Finset.range d, (-(x:ℤ))^i) = (c:ℤ) := by
    apply mul_right_cancel₀ (by positivity : (x:ℤ)+1 ≠ 0)
    have hsum := geom_sum_mul_neg (-(x:ℤ)) d
    rw [ho.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at hsum
    have hc' : (x:ℤ)^d + 1 = (x+1 : ℤ)*c := by exact_mod_cast hc
    rw [add_comm (x:ℤ), hsum, add_comm, hc']
    ring
  have haf : (x : ZMod r) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr ha
  have hcast := congrArg (Int.cast : ℤ → ZMod r) hg
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_natCast,
    haf, neg_neg, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, (ZMod.natCast_eq_zero_iff _ _).mpr hb] at hcast
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

private theorem neg {t r : ℕ} (hd : r ∣ 2^t+1) : (2 : ZMod r)^t = -1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem doubled {t r : ℕ} (hd : r ∣ 2^t+1) : (2 : ZMod r)^(2*t) = 1 := by
  rw [mul_comm, pow_mul, neg hd]
  ring

private theorem no_smaller {r t v : ℕ} (h : orderOf (2 : ZMod r) = 2*t)
    (hv : 0 < v) (hlt : v < t) : ¬ r ∣ 2^v+1 := by
  intro hd
  have hdiv := orderOf_dvd_of_pow_eq_one (doubled hd)
  rw [h] at hdiv
  have := Nat.le_of_dvd (by omega) hdiv
  omega

private theorem order {a j q r : ℕ} (hq : q.Prime) (ho : Odd q)
    (hr : r.Prime) (hd : r ∣ 2^(2^a*q^j*q)+1) (hn : ¬r ∣ 2^(2^a*q^j)+1) :
    orderOf (2 : ZMod r) = 2*(2^a*q^j*q) := by
  let u := 2^a*q^j
  have hu : 0 < u := Nat.mul_pos (by positivity) (pow_pos hq.pos _)
  have ht : 0 < u*q := Nat.mul_pos hu hq.pos
  change r ∣ 2^(u*q)+1 at hd
  change ¬r ∣ 2^u+1 at hn
  have hne : (1 : ZMod r) ≠ -1 := by
    intro he
    have hz : ((2:ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact (congrArg (fun z : ZMod r => z+1) he).trans (neg_add_cancel _)
    have htwo := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    subst r
    have h := neg hd
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow ht.ne'] at h
    exact (by decide : (0 : ZMod 2) ≠ -1) h
  refine orderOf_eq_of_pow_and_pow_div_prime (doubled hd) ?_
  intro p hp hpd
  have h : p = 2 ∨ p = q := by
    rcases hp.dvd_mul.mp hpd with h|h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact .inr ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  rcases h with rfl|rfl
  · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), neg hd]
    exact Ne.symm hne
  · intro hpow
    rw [← mul_assoc, Nat.mul_div_cancel _ hq.pos] at hpow
    apply hn
    have hn' := neg hd
    obtain ⟨k,hk⟩ := ho
    rw [hk, mul_add, mul_one, ← mul_assoc, mul_comm u 2, pow_add,
        pow_mul _ (2*u), hpow, one_pow, one_mul] at hn'
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hn', neg_add_cancel]

/-- k = 2^a q^(j+1) with q odd prime and q not dividing 2^(2^a)+1.
This includes k = q and q² for every prime q ≥ 5. -/
theorem primitive (a j : ℕ) {q : ℕ} (hq : q.Prime) (ho : Odd q)
    (hf : ¬q ∣ 2^(2^a)+1) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ Odd ((2^(2^a*q^(j+1))+1 : ℕ).factorization r) ∧
      orderOf (2 : ZMod r) = 2*(2^a*q^(j+1)) := by
  rw [pow_succ q, ← mul_assoc (2^a)]
  let u := 2^a*q^j
  let x : ℕ := 2^u
  have hu : 0 < u := Nat.mul_pos (by positivity) (pow_pos hq.pos _)
  have hx : 0 < x := pow_pos (by decide) _
  have he : Even x := (by decide : Even (2:ℕ)).pow_of_ne_zero hu.ne'
  have hdiv : x+1 ∣ x^q+1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  obtain ⟨c,hc⟩ := hdiv
  have hns := quotient hx he ho hq.one_lt hc
  rw [Nat.isSquare_iff_even_factorization] at hns
  push Not at hns
  obtain ⟨r,hr,hodd⟩ := hns
  have hrc : r ∣ c := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn, Nat.odd_iff] at hodd
    contradiction
  have hnx : ¬r ∣ x+1 := by
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (overlap ho hc hd hrc)
    subst r
    let : Fact q.Prime := ⟨hq⟩
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    unfold x u at h0
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, pow_mul _ (2^a),
      ZMod.pow_card_pow] at h0
    apply hf
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    exact h0
  have hprod : 2^(u*q)+1 = (x+1)*c := by rw [pow_mul]; exact hc
  have hd : r ∣ 2^(u*q)+1 := hprod.symm ▸ dvd_mul_of_dvd_right hrc (x+1)
  have hord := order (a := a) (j := j) hq ho hr hd hnx
  have ht : 1 < u*q := lt_of_lt_of_le hq.one_lt (Nat.le_mul_of_pos_left _ hu)
  have h5 : 5 ≤ r := by
    have h3 := no_smaller hord (by decide : 0 < 1) ht
    have h2 : r ≠ 2 := by
      rintro rfl
      have hh := neg hd
      rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega : u*q ≠ 0)] at hh
      exact (by decide : (0 : ZMod 2) ≠ -1) hh
    have hne3 : r ≠ 3 := by rintro rfl; exact h3 (by decide)
    have h4 : r ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hr)
    have := hr.two_le
    omega
  refine ⟨r,hr,h5,?_,hord⟩
  change Odd ((2^(u*q)+1 : ℕ).factorization r)
  rw [hprod, Nat.factorization_mul (by omega) (by nlinarith [show 0 < x^q from pow_pos hx q]),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnx, zero_add]
  exact hodd

/-- At the distinguished label one prime survives every product of
factors with exponents not divisible by the label, even larger ones. -/
theorem product (a j : ℕ) {q : ℕ} (hq : q.Prime) (ho : Odd q)
    (hf : ¬q ∣ 2^(2^a)+1) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ ∀ S : Finset ℕ, (∀ v ∈ S, ¬2^a*q^(j+1) ∣ v) →
      Odd (((2^(2^a*q^(j+1))+1) * ∏ v ∈ S, (2^v+1 : ℕ)).factorization r) := by
  obtain ⟨r,hr,h5,hodd,hord⟩ := primitive a j hq ho hf
  refine ⟨r,hr,h5,fun S hs => ?_⟩
  have hn : ¬ r ∣ ∏ v ∈ S, (2^v+1 : ℕ) := by
    intro h
    obtain ⟨v,hv,hd⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
    have hdiv := orderOf_dvd_of_pow_eq_one (doubled hd)
    rw [hord] at hdiv
    exact hs v hv (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdiv)
  have hz : (∏ v ∈ S, (2^v+1 : ℕ)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (by intro v _; exact Nat.succ_ne_zero _)
  rw [Nat.factorization_mul (Nat.succ_ne_zero _) hz, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  exact hodd

end Yamamura.Research.EvenBaseDescent
