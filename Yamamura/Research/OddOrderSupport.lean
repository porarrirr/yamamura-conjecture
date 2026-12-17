module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push

/-! # Removing the prime powers absent from a conductor

All bounds use the original degree m². Only the modulus of the
multiplicative order changes. See research/strategies/odd-order-support.md.
-/

public section
namespace Yamamura.Research.OddOrderSupport

variable {m d p f k B : ℕ}

/-- Keep the full powers of precisely the primes of d. -/
theorem split (hm : 0 < m) (hd : d ∣ m^2) :
    ∃ u M : ℕ, m = u*M ∧ u.Coprime d ∧ d ∣ M^2 ∧
      ∀ r : ℕ, r.Prime → r ∣ M → r ∣ d := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ d
    · exact ⟨1, m, one_mul m |>.symm, Nat.coprime_one_left _, hd, h⟩
    push Not at h
    obtain ⟨r, hr, ⟨a, ha⟩, hrd⟩ := h
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ⟨r, ha.trans (mul_comm r a)⟩ hm
    have ham : a < m := by
      rw [ha]
      exact lt_mul_of_one_lt_left ha0 hr.one_lt
    rw [ha, mul_pow] at hd
    have hc := hr.coprime_iff_not_dvd.mpr hrd
    obtain ⟨u, M, he, hu, hM, hs⟩ := ih a ham ha0 ((hc.symm.pow_right 2).dvd_of_dvd_mul_left hd)
    exact ⟨r*u, M, by rw [ha, he, mul_assoc], hc.mul_left hu, hM, hs⟩

private theorem order_dvd (hp : 1 < p) (j i : ℕ) :
    orderOf (p : ZMod j) ∣ i ↔ j ∣ p^i - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod j),
    ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
    Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))]

/-- No new prime in the quotient. The order can only grow by a divisor of k. -/
theorem lift (hp : 1 < p) (hd : Odd d) (hk : Odd k)
    (hs : ∀ r : ℕ, r.Prime → r ∣ k → r ∣ d)
    (hf : 0 < f) (hf' : orderOf (p : ZMod d) ∣ f) :
    orderOf (p : ZMod (d*k)) ∣ f*k := by
  have h1 := Nat.one_lt_pow hf.ne' hp
  have h2 := Nat.one_lt_pow hk.pos.ne' h1
  rw [order_dvd hp, pow_mul]
  have hdiv := (order_dvd hp d f).mp hf'
  apply (Nat.factorization_prime_le_iff_dvd (Nat.mul_pos hd.pos hk.pos).ne'
    (Nat.sub_ne_zero_of_lt h2)).mp
  intro r hr
  by_cases hrd : r ∣ d
  · have : Fact r.Prime := ⟨hr⟩
    have hle := (Nat.factorization_prime_le_iff_dvd hd.pos.ne'
      (Nat.sub_ne_zero_of_lt h1)).mpr hdiv r hr
    have he := Nat.multiplicity_pow_sub_pow (hd.of_dvd_nat hrd) h1
      (hrd.trans hdiv) (by
        intro h
        have hx := Nat.dvd_sub h (hrd.trans hdiv)
        rw [Nat.sub_sub_self h1.le] at hx
        exact hr.not_dvd_one hx) hk.pos.ne'
    simp only [Nat.multiplicity_eq_factorization hr, one_pow] at he
    rw [Nat.factorization_mul hd.pos.ne' hk.pos.ne', Finsupp.add_apply, he]
    exact Nat.add_le_add_right hle _
  · rw [Nat.factorization_eq_zero_of_not_dvd
          (show ¬ r ∣ d*k from fun h => hrd ((hr.dvd_mul.mp h).elim id (hs r hr)))]
    exact Nat.zero_le _

/-- A simultaneous cover. For fixed u all conductors use the same order
modulo M², with odd parity and the same cutoff B M². -/
theorem cover (hm : Odd m) (hp : 1 < p) (hd : d ∣ m^2) (hb : m^2 ≤ B*d)
    (hf : Odd (orderOf (p : ZMod d))) (hsmall : p * orderOf (p : ZMod d) < m^2) :
    ∃ u M : ℕ, m = u*M ∧ u.Coprime M ∧ u^2 ≤ B ∧ d ∣ M^2 ∧
      Odd (orderOf (p : ZMod (M^2))) ∧ p * orderOf (p : ZMod (M^2)) < B*M^2 := by
  obtain ⟨u, M, he, hu, ⟨k, hk⟩, hs⟩ := split hm.pos hd
  have hM : Odd M := hm.of_dvd_nat ⟨u, he.trans (mul_comm u M)⟩
  have hM2 : Odd (M^2) := hM.pow
  have hd' := (show Odd (m^2) from hm.pow).of_dvd_nat hd
  have hk' : Odd k := hM2.of_dvd_nat ⟨d, hk.trans (mul_comm d k)⟩
  have hl : orderOf (p : ZMod (M^2)) ∣ orderOf (p : ZMod d)*k := by
    rw [hk]
    apply lift hp hd' hk' _ hf.pos (dvd_refl _)
    exact fun r hr h => hs r hr (hr.dvd_of_dvd_pow (h.trans (dvd_of_mul_left_dvd
      (show d*k ∣ M^2 from dvd_of_eq hk.symm))))
  have hc : u.Coprime M := Nat.coprime_of_dvd fun r hr hru hrM =>
    hr.not_dvd_one (by rw [← hu.gcd_eq_one]; exact Nat.dvd_gcd hru (hs r hr hrM))
  refine ⟨u, M, he, hc, ?_, ⟨k, hk⟩, (hf.mul hk').of_dvd_nat hl, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hM2.pos
    rw [← mul_pow, ← he]
    exact hb.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hM2.pos ⟨k, hk⟩))
  · calc
      _ ≤ p * (orderOf (p : ZMod d)*k) :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hf.pos hk'.pos) hl)
      _ < m^2*k := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hsmall hk'.pos
      _ ≤ B*d*k := Nat.mul_le_mul_right _ hb
      _ = B*M^2 := by rw [mul_assoc, ← hk]

/-- Prefix weights for an ordered list of possible next primes. At each step
the fraction surviving the local order condition is a i. A marked transition
with a i ≤ 1/A consumes at least (A-1) times its own mass. -/
theorem rare_prefix {n : ℕ} {P a : ℕ → ℚ} {A : ℚ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range n) (hp : ∀ i, 0 ≤ P i)
    (ha : ∀ i < n, a i ≤ 1) (hstep : ∀ i < n, P (i+1) = P i * a i)
    (hrare : ∀ i ∈ S, A * a i ≤ 1) :
    (A - 1) * ∑ i ∈ S, P (i+1) ≤ P 0 - P n := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ S, (P i - P (i+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [sub_mul, one_mul, sub_le_sub_iff_right, hstep i (Finset.mem_range.mp (hS hi)),
        mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (hrare i hi) (hp i)).trans_eq (mul_one _)
    _ ≤ ∑ i ∈ Finset.range n, (P i - P (i+1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hS
      intro i hi _
      have hil := Finset.mem_range.mp hi
      rw [hstep i hil]
      exact sub_nonneg.mpr (mul_le_of_le_one_right (hp i) (ha i hil))
    _ = _ := Finset.sum_range_sub' P n

end Yamamura.Research.OddOrderSupport
