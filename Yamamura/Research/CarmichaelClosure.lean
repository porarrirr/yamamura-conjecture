module

public import Yamamura.Research.CarmichaelExceptionList
import Mathlib.Data.Finset.Max

/-! # Finite certificates for all roots in a Carmichael divisibility class

Closure for a single multiple of the exponent avoids both an upper limit
on the root and a bound on the number of its prime factors.
-/

public section
namespace Yamamura.Research.CarmichaelClosure

open ArithmeticFunction CarmichaelExceptionList

/-- If the predecessors allowed by tU have all their possible prime
powers in U, then U contains every odd root with λ(m²) dividing tm. -/
theorem dvd_of_closed {m t U : ℕ} (ho : Odd m) (ht : 0 < t) (hU : 0 < U)
    (h : carmichael (m ^ 2) ∣ t * m)
    (hc : ∀ p : ℕ, p.Prime → p ≠ 2 → p - 1 ∣ t * U → p ^ (t.factorization p + 1) ∣ U) :
    m ∣ U := by
  have hm := ho.pos
  apply (Nat.factorization_le_iff_dvd hm.ne' hU.ne').mp
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hp : p.Prime
    · by_cases hd : p ∣ m
      · have h2 : p ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
        have hpred : p - 1 ∣ t * U := by
          have h0 : p - 1 ∣ t * m := by
            rw [← carmichael_of_prime hp]
            exact (carmichael_dvd (hd.trans (dvd_pow_self _ (by decide)))).trans h
          have hp0 : p - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt)
          apply (Nat.factorization_le_iff_dvd hp0 (Nat.mul_pos ht hU).ne').mp
          intro q
          by_cases hq : q ∣ p - 1
          · have hqp := (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hq).trans_lt
              (Nat.sub_lt hp.pos (by decide))
            have hq0 := (Nat.factorization_le_iff_dvd hp0 (Nat.mul_pos ht hm).ne').mpr h0 q
            rw [Nat.factorization_mul ht.ne' hm.ne', Finsupp.add_apply] at hq0
            rw [Nat.factorization_mul ht.ne' hU.ne', Finsupp.add_apply]
            exact hq0.trans (Nat.add_le_add_left (ih q hqp) _)
          · rw [Nat.factorization_eq_zero_of_not_dvd hq]
            exact Nat.zero_le _
        have ha := hp.factorization_pos_of_dvd hm.ne' hd
        have hpow : p ^ m.factorization p ∣ m :=
          (hp.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl
        have hp2 : (p ^ m.factorization p) ^ 2 ∣ m ^ 2 := by
          rw [sq, sq m]
          exact mul_dvd_mul hpow hpow
        have hd2 := (carmichael_dvd hp2).trans h
        rw [← pow_mul, carmichael_pow_of_prime_ne_two _ hp h2,
          Nat.totient_prime_pow hp (by omega)] at hd2
        have hval := (hp.pow_dvd_iff_le_factorization (Nat.mul_pos ht hm).ne').mp
          (dvd_trans (dvd_mul_right _ _) hd2)
        rw [Nat.factorization_mul ht.ne' hm.ne', Finsupp.add_apply] at hval
        have hens := (hp.pow_dvd_iff_le_factorization hU.ne').mp (hc p hp h2 hpred)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime m hp]
      exact Nat.zero_le _

/-- If U itself qualifies and one required prime power is missing, a
single multiplication by its prime gives a strictly larger example. -/
theorem extend_root {t U p : ℕ} (ht : 0 < t) (hU : 0 < U) (hu : carmichael (U ^ 2) ∣ t * U)
    (hp : p.Prime) (h2 : p ≠ 2) (hd : p - 1 ∣ t * U)
    (hv : U.factorization p ≤ t.factorization p) :
    carmichael ((U * p) ^ 2) ∣ t * (U * p) := by
  have hsplit : (U * p) ^ 2 =
      p ^ ((U.factorization p + 1) * 2) * (ordCompl[p] U) ^ 2 := by
    rw [pow_mul, ← mul_pow, pow_succ p (U.factorization p), mul_right_comm,
      Nat.ordProj_mul_ordCompl_eq_self]
  have hcop : Nat.Coprime p (p - 1) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos (by decide)))
  have hm : t * U ∣ t * (U * p) := mul_dvd_mul_left _ (dvd_mul_right ..)
  rw [hsplit, carmichael_mul ((Nat.coprime_ordCompl hp hU.ne').pow _ _),
      carmichael_pow_of_prime_ne_two _ hp h2, Nat.totient_prime_pow hp (by omega)]
  apply Nat.lcm_dvd
  · refine (hcop.pow_left _).mul_dvd_of_dvd_of_dvd ?_ (hd.trans hm)
    apply (hp.pow_dvd_iff_le_factorization (Nat.mul_pos ht (Nat.mul_pos hU hp.pos)).ne').mpr
    rw [Nat.factorization_mul ht.ne' (Nat.mul_pos hU hp.pos).ne',
      Nat.factorization_mul hU.ne' hp.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
      hp.factorization_self]
    omega
  · exact (carmichael_dvd (pow_dvd_pow_of_dvd (Nat.ordCompl_dvd U p) 2)).trans (hu.trans hm)

/-- A finite certificate, depending only on t, is also necessary for
boundedness. The maximum root, if one exists, is a certificate. -/
theorem bounded_iff {t : ℕ} (ht : 0 < t) :
    (∃ B : ℕ, ∀ m : ℕ, Odd m → carmichael (m ^ 2) ∣ t * m → m ≤ B) ↔
    ∃ U : ℕ, 0 < U ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p - 1 ∣ t * U →
      p ^ (t.factorization p + 1) ∣ U := by
  classical
  constructor
  · rintro ⟨B,hB⟩
    let s := (Finset.range (B + 1)).filter fun m => Odd m ∧ carmichael (m ^ 2) ∣ t * m
    have mem (m : ℕ) (ho : Odd m) (hd : carmichael (m ^ 2) ∣ t * m) : m ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB m ho hd)), ho, hd⟩
    have hne : s.Nonempty := ⟨1, mem 1 odd_one (by simp)⟩
    let U := s.max' hne
    obtain ⟨ho, hu⟩ := (Finset.mem_filter.mp (s.max'_mem hne)).2
    have hU : 0 < U := ho.pos
    refine ⟨U, hU, ?_⟩
    intro p hp h2 hd
    rw [hp.pow_dvd_iff_le_factorization hU.ne']
    by_contra! hn
    have hv := extend_root ht hU hu hp h2 hd (by omega)
    have hmem := mem (U * p) (ho.mul (hp.odd_of_ne_two h2)) hv
    have hle : U * p ≤ U := Finset.le_max' s _ hmem
    have := Nat.mul_le_mul_left U hp.two_le
    omega
  · rintro ⟨U,hU,hc⟩
    exact ⟨U, fun m ho hd => Nat.le_of_dvd hU (dvd_of_closed ho ht hU hd hc)⟩

/-- The small prime factors 3, 7, 43, 13 suffice to obstruct all eight
ways of adjoining a divisor of v to an even divisor of 1806. -/
private theorem predecessor {p d e : ℕ} (hp : p.Prime) (hd : d ∣ 903)
    (he : e % 11739 = 1) (hpe : p = 2 * d * e + 1) : p ∣ 903 := by
  have h3 : 3 ∣ p → p = 3 := (hp.dvd_iff_eq (by decide)).mp
  have h7 : 7 ∣ p → p = 7 := (hp.dvd_iff_eq (by decide)).mp
  have h13 : 13 ∣ p → p = 13 := (hp.dvd_iff_eq (by decide)).mp
  have h43 : 43 ∣ p → p = 43 := (hp.dvd_iff_eq (by decide)).mp
  change d ∣ 3 * (7 * 43) at hd
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨c,f,hc,hf,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  have hor : p = 3 ∨ p = 7 ∨ p = 43 := by
    rcases (Nat.dvd_prime (show Nat.Prime 3 by decide)).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime (show Nat.Prime 7 by decide)).mp hc with rfl | rfl <;>
      rcases (Nat.dvd_prime (show Nat.Prime 43 by decide)).mp hf with rfl | rfl <;>
      omega
  rcases hor with rfl | rfl | rfl <;> decide

/-- Forbidden multipliers need not be bounded. Every extra prime in v
is invisible to the predecessor tests if it is 1 modulo 3·7·13·43. -/
theorem dvd_903_of_factors {m v : ℕ} (ho : Odd m) (hv : 0 < v)
    (hcon : ∀ q : ℕ, q.Prime → q ∣ v → q % 11739 = 1)
    (h : carmichael (m ^ 2) ∣ 2 * v * m) : m ∣ 903 := by
  have allDiv : ∀ e : ℕ, e ∣ v → e % 11739 = 1 := by
    intro e
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      intro he
      by_cases h1 : e = 1
      · simp [h1]
      obtain ⟨q,hq,hqe⟩ := Nat.exists_prime_and_dvd h1
      have hc := hcon q hq (hqe.trans he)
      obtain ⟨b,rfl⟩ := hqe
      have hpos := Nat.pos_of_dvd_of_pos he hv
      have hlt : b < q * b := by
        have := Nat.mul_le_mul_right b hq.two_le
        omega
      rw [Nat.mul_mod, hc, ih b hlt ((dvd_mul_left ..).trans he)]
  refine dvd_of_closed ho (Nat.mul_pos (by decide) hv) (by decide) h ?_
  intro p hp h2 hd
  obtain ⟨u,hu⟩ := even_iff_two_dvd.mp (hp.even_sub_one h2)
  rw [hu, mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2), mul_comm v] at hd
  obtain ⟨d,e,hdd,he,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hpu := predecessor hp hdd (allDiv e he) (by rw [mul_assoc, ← hu, Nat.sub_add_cancel hp.pos])
  have hn : ¬ p ∣ 2 * v := by
    intro hdiv
    rcases hp.dvd_mul.mp hdiv with htwo | hpv
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp htwo)
    · have := hcon p hp hpv
      have := Nat.le_of_dvd (show 0 < 903 by decide) hpu
      have := hp.one_lt
      omega
  rw [Nat.factorization_eq_zero_of_not_dvd hn, zero_add, pow_one]
  exact hpu

/-- No size bound or restriction on ω(m). -/
theorem dvd_903 {m : ℕ} (ho : Odd m) (h : carmichael (m ^ 2) ∣ 2 * m) :
    m ∣ 903 := by
  refine dvd_903_of_factors (v := 1) ho (by decide) ?_ h
  exact fun q hq hd => False.elim (hq.not_dvd_one hd)

/-- In particular every residual root has normalized exponent at least four. -/
theorem four_mul_le {m : ℕ} (ho : Odd m) (hl : 903 < m) :
    4 * m ≤ carmichael (m ^ 2) := by
  obtain ⟨t, ht⟩ := root_dvd m ho
  rw [mul_comm] at ht
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hn : ¬ 2 ∣ m := fun he => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr he)
  have h2 : p ≠ 2 := by rintro rfl; exact hn hd
  have he : 2 ∣ t * m := by
    rw [← ht]
    refine (even_iff_two_dvd.mp (hp.even_sub_one h2)).trans ?_
    rw [← carmichael_of_prime hp]
    exact carmichael_dvd (hd.trans (dvd_pow_self _ (by decide)))
  have ht2 := (Nat.prime_two.dvd_mul.mp he).resolve_right hn
  have hc : 0 < carmichael (m ^ 2) :=
    Nat.pos_of_dvd_of_pos (carmichael_dvd_totient _) (Nat.totient_pos.mpr (Nat.pow_pos ho.pos))
  rw [ht] at hc ⊢
  have ht0 : 0 < t := Nat.pos_of_mul_pos_right hc
  have htne : t ≠ 2 := by
    intro hte
    rw [hte] at ht
    exact (Nat.not_le_of_lt hl) (Nat.le_of_dvd (by decide) (dvd_903 ho (dvd_of_eq ht)))
  exact Nat.mul_le_mul_right m (by omega)

end Yamamura.Research.CarmichaelClosure
