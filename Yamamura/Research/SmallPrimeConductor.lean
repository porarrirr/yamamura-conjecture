module

public import Yamamura.Research.ActualRelativeDegree
public import Yamamura.Research.OddSquareConductor
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A simultaneous exclusion for the upper conductors

All primes of the conductor must see the **same** sign. No congruence
modulo a higher prime power, and no hypothesis on the lower valuations,
is used in the exclusion.
-/

@[expose] public section

namespace Yamamura.Research.SmallPrimeConductor

open Polynomial Finset ClearedTruncatedLog TruncatedLogConductorProduct ActualRelativeDegree

variable {p d D m n : ℕ}

def UniformSign (p d : ℕ) : Prop :=
  (∀ l : ℕ, l.Prime → l ∣ d → l ∣ p - 1) ∨
  (∀ l : ℕ, l.Prime → l ∣ d → l ∣ p + 1)

private theorem twice_le {a b : ℕ} (ha : Odd a) (hb : Even b)
    (hb' : 0 < b) (hab : a ∣ b) : 2*a ≤ b := by
  have h2 : 2 ∣ b := even_iff_two_dvd.mp hb
  exact Nat.le_of_dvd hb' (ha.coprime_two_left.mul_dvd_of_dvd_of_dvd h2 hab)

private theorem power_bound {q g : ℕ} (hq : Odd q) (hq1 : 1 < q) (hg : 0 < g)
    (hDo : Odd D) (hD : 1 < D) (hu : D ∣ q-1 ∨ (D ∣ q+1 ∧ 2 ≤ g)) :
    2*D < q*g ∧ 4*D^2 < q^2*g ∧ 3*D < 2*q := by
  rw [Nat.odd_iff] at hq
  rcases hu with hu|⟨hu, hg2⟩
  · have h := twice_le hDo (even_iff_two_dvd.mpr (by omega)) (by omega) hu
    refine ⟨lt_of_lt_of_le (by omega : 2*D < q) (Nat.le_mul_of_pos_right q hg),
      lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_right (q^2) hg), by omega⟩
    nlinarith [Nat.pow_lt_pow_left (show 2*D < q by omega) (by decide : 2 ≠ 0)]
  · have hc := twice_le hDo (even_iff_two_dvd.mpr (by omega)) (by omega) hu
    have h3 : 3 ≤ D := by rw [Nat.odd_iff] at hDo; omega
    have h5 : 5 ≤ q := by omega
    refine ⟨lt_of_lt_of_le (by omega : 2*D < q*2) (Nat.mul_le_mul_left _ hg2),
      lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (q^2) hg2), by omega⟩
    nlinarith [Nat.pow_le_pow_left hc 2]

/-- Every prime of D divides q+1. A divisor of q²−1 supported there
already divides q+1, since D is odd. -/
private theorem plus_side {q : ℕ} (hq : 1 < q) (ho : Odd D)
    (hs : ∀ l : ℕ, l.Prime → l ∣ D → l ∣ q+1) :
    D.Coprime (q-1) ∧ q^2-1 = (q-1)*(q+1) := by
  constructor
  · apply Nat.coprime_of_dvd'
    intro l hl hld hlp
    have h2 : l ∣ 2 := by
      have := Nat.dvd_sub (hs l hl hld) hlp
      rwa [show q+1-(q-1) = 2 by omega] at this
    have hn := ho.of_dvd_nat hld
    exact False.elim ((by decide : ¬ Odd 2) ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2 ▸ hn))
  · have hqe : q = q-1+1 := by omega
    set a := q-1
    rw [hqe, show (a+1)^2 = a*(a+1+1)+1 by ring, Nat.add_sub_cancel]

/-- The cutoff depends on p, the signed power q = p^k and one
leading digit. It is bounded by q²p independently of n. -/
def cutoff (p k n : ℕ) : ℕ := (p^k)^2 * (n / p ^ Nat.log p n)

theorem cutoff_le {k : ℕ} (hp : p.Prime) (hn : (p^k)^2 ≤ n) : cutoff p k n ≤ n := by
  rw [← pow_mul] at hn
  unfold cutoff
  rw [← pow_mul]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (Nat.le_log_of_pow_le hp.one_lt hn))).trans
    (Nat.mul_div_le n _)

/-- A common sign need only be reached by some power q = p^k.
If q ≤ n the top layers disappear. For q² ≤ n use `cutoff_le`. -/
theorem conductor_cut {k : ℕ} (hp : p.Prime) (hk : 0 < k) (hn : p ≤ n)
    (hd : 1 < d) (ho : Odd d) (hs : UniformSign (p^k) d)
    (hres : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))) :
    (p^k ≤ n → 3*d < n) ∧ 2*d^2 < cutoff p k n := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero d := ⟨by omega⟩
  have hp1 := hp.one_lt
  let q := p^k
  have hpq : p ≤ q := Nat.le_self_pow hk.ne' _
  have hq : 1 < q := hp1.trans_le hpq
  obtain ⟨r, hr, hr1, hsup, hpm⟩ :
      ∃ r : ℕ, r ∣ d ∧ 1 < r ∧ (∀ l : ℕ, l.Prime → l ∣ d → l ∣ r) ∧
        (r ∣ q-1 ∨ r ∣ q+1) := by
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hd.ne'
    have hgl (a : ℕ) (ha : l ∣ a) := Nat.lt_of_lt_of_le hl.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left a ho.pos) (Nat.dvd_gcd hld ha))
    rcases hs with hs|hs
    · exact ⟨_, Nat.gcd_dvd_left d (q-1), hgl _ (hs l hl hld),
        fun q hq h => Nat.dvd_gcd h (hs q hq h), Or.inl (Nat.gcd_dvd_right ..)⟩
    · exact ⟨_, Nat.gcd_dvd_left d (q+1), hgl _ (hs l hl hld),
        fun q hq h => Nat.dvd_gcd h (hs q hq h), Or.inr (Nat.gcd_dvd_right ..)⟩
  have hc : p.Coprime d := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hdv := hsup p hp h
    have hdiv : p ∣ q := dvd_pow_self p hk.ne'
    apply hp.ne_one
    apply Nat.eq_one_of_dvd_one
    rcases hpm with hpm|hpm
    · have := Nat.dvd_sub hdiv (hdv.trans hpm)
      rwa [show q-(q-1) = 1 by omega] at this
    · exact (Nat.dvd_add_iff_right hdiv).mpr (hdv.trans hpm)
  let e := Nat.log p n
  have he : 0 < e := Nat.log_pos hp1 hn
  have hl : p^e ≤ n := Nat.pow_log_le_self _ (by omega)
  have hu : n < p^(e+1) := Nat.lt_pow_succ_log_self hp1 n
  have hf := actual_order_lt hd hc he hl hu hres
  have hf' := orderOf_pos (ZMod.unitOfCoprime p hc)
  have hp2 : 2 < p := by
    have hb : n / p^e < p := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.pos), mul_comm]
      rwa [pow_succ] at hu
    omega
  have hqo : Odd q := (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))).pow
  obtain ⟨w, D, hw, hed, hrD, hret, hF, hcap⟩ :=
    actual_relative_degree hd ho hc hr hr1 hsup he hl hu hres
  have hdD : D ∣ d := ⟨w, hed⟩
  have hD := hr1.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdD ho.pos) hrD)
  have hDo := ho.of_dvd_nat hdD
  have : NeZero r := ⟨by omega⟩
  let g := orderOf (ZMod.unitOfCoprime p (hc.of_dvd_right hr))
  have hg : 0 < g := orderOf_pos _
  have hret' (a : ℕ) (ha : r ∣ p^a-1) : D ∣ p^a-1 :=
    hret.trans ((Nat.pow_sub_one_dvd_pow_sub_one_iff hp1).mpr
      ((order_test (hc.of_dvd_right hr) a).mpr ha))
  have hside : D ∣ q-1 ∨ (D ∣ q+1 ∧ 2 ≤ g) := by
    rcases hpm with hpm|hpm
    · exact Or.inl (hret' k hpm)
    obtain ⟨hc', hmul⟩ := plus_side hq hDo fun l hl hld => (hsup l hl (hld.trans hdD)).trans hpm
    have hh : D ∣ q^2-1 := by
      unfold q
      rw [← pow_mul]
      apply hret'
      rw [pow_mul]
      change r ∣ q^2-1
      rw [hmul]
      exact dvd_mul_of_dvd_right hpm _
    rw [hmul] at hh
    refine Or.inr ⟨hc'.dvd_of_dvd_mul_left hh, ?_⟩
    by_contra! h
    have h1 : g = 1 := by omega
    have hdq : D ∣ q-1 := hret.trans
      ((Nat.pow_sub_one_dvd_pow_sub_one_iff hp1).mpr (show g ∣ k by rw [h1]; exact one_dvd _))
    exact hD.ne' (Nat.eq_one_of_dvd_coprimes hc' (dvd_refl _) hdq)
  obtain ⟨hlin, hsq, hthree⟩ := power_bound hqo hq hg hDo hD hside
  rw [hF] at hcap
  let b := n / p^e
  have bound : g*w^2 ≤ 2*b := by
    calc
      g*w^2 = w*g*w := by ring
      _ ≤ 2*b := hcap
  constructor
  · intro hqn
    have hke : k ≤ e := Nat.le_log_of_pow_le hp1 hqn
    have hq' : q ≤ p^e := Nat.pow_le_pow_right hp.pos hke
    by_cases hw1 : w = 1
    · rw [hw1, mul_one] at hed
      have ht : 2 * p^e ≤ n := (Nat.le_div_iff_mul_le (Nat.pow_pos hp.pos)).mp (by omega)
      have := (Nat.mul_le_mul_left 2 hq').trans ht
      omega
    have hwo : Odd w := ho.of_dvd_nat (show w ∣ d from ⟨D, hed.trans (Nat.mul_comm ..)⟩)
    have hw3 : 3 ≤ w := by rw [Nat.odd_iff] at hwo; omega
    have hl' : 2*(3*d) < 2*n := calc
      2*(3*d) = 2*D*(3*w) := by rw [hed]; ring
      _ ≤ 2*D*w^2 := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul_right w hw3)
      _ < q*g*w^2 := Nat.mul_lt_mul_of_pos_right hlin (by positivity)
      _ = q*(g*w^2) := by ring
      _ ≤ p^e*(2*b) := Nat.mul_le_mul hq' bound
      _ = 2*(p^e*b) := by ring
      _ ≤ 2*n := Nat.mul_le_mul_left _ (Nat.mul_div_le n _)
    omega
  · have hl' : 4*d^2 < 2*(q^2*b) := calc
      4*d^2 = 4*D^2*w^2 := by rw [hed, mul_pow, mul_assoc]
      _ < q^2*g*w^2 := Nat.mul_lt_mul_of_pos_right hsq (by positivity)
      _ = q^2*(g*w^2) := by ring
      _ ≤ q^2*(2*b) := Nat.mul_le_mul_left _ bound
      _ = 2*(q^2*b) := by ring
    change 2*d^2 < q^2*b
    omega

/-- The degree and constant term of the integral polynomial stay fixed. -/
noncomputable def low (n B : ℕ) : ℤ :=
  ∏ d ∈ (n.divisors.erase 1).filter (fun d => 2*d^2 < B),
    (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

/-- For any B at least the cutoff, discarding the conductors
with 2d² ≥ B leaves the entire valuation unchanged. -/
theorem valuation_low {k B : ℕ} (hp : p.Prime) (hk : 0 < k) (hn : p ≤ n)
    (ho : Odd n) (hs : UniformSign (p^k) n) (hB : cutoff p k n ≤ B) :
    (conductorProduct n).natAbs.factorization p = (low n B).natAbs.factorization p := by
  let S := n.divisors.erase 1
  let R := fun d : ℕ => (cyclotomic d ℤ).resultant (integralPoly n (denominator n))
  let H := ∏ d ∈ S.filter (fun d => ¬ 2*d^2 < B), R d
  have hEq : conductorProduct n = low n B * H :=
    (prod_filter_mul_prod_filter_not S (fun d => 2*d^2 < B) R).symm
  have hH : ¬ p ∣ H.natAbs := by
    rw [← Int.natCast_dvd]
    intro h
    obtain ⟨d, hd, hdv⟩ := (Nat.prime_iff_prime_int.mp hp).exists_mem_finset_dvd h
    obtain ⟨hm, hge⟩ := mem_filter.mp hd
    obtain ⟨hne, hd'⟩ := mem_erase.mp hm
    have hdn := (Nat.mem_divisors.mp hd').1
    have hpos := Nat.pos_of_dvd_of_pos hdn ho.pos
    have hu : UniformSign (p^k) d := hs.imp
      (fun ha l hl hld => ha l hl (hld.trans hdn))
      (fun ha l hl hld => ha l hl (hld.trans hdn))
    exact hge ((conductor_cut hp hk hn
      (by omega) (ho.of_dvd_nat hdn) hu hdv).2.trans_le hB)
  rw [hEq, Int.natAbs_mul]
  by_cases hl : (low n B).natAbs = 0
  · simp [hl]
  have h0 : H.natAbs ≠ 0 := by intro h; exact hH (h ▸ dvd_zero _)
  rw [Nat.factorization_mul hl h0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hH, add_zero]

/-- One surviving odd valuation in the low product is sufficient,
including when it occurs in several of those low factors. -/
theorem symmetric_of_low {k B : ℕ} (hm : 3 ≤ m) (ho : Odd m) (hp : p.Prime)
    (hk : 0 < k) (hle : p ≤ m^2) (hs : UniformSign (p^k) m)
    (hB : cutoff p k (m^2) ≤ B) (h : Odd ((low (m^2) B).natAbs.factorization p)) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  have hs' : UniformSign (p^k) (m^2) := hs.imp
    (fun ha l hl hld => ha l hl (hl.dvd_of_dvd_pow hld))
    (fun ha l hl hld => ha l hl (hl.dvd_of_dvd_pow hld))
  apply (OddSquare.galois_iff hm).mpr
  apply discr_not_isSquare_of_odd_conductorProduct (p := p) (pow_two m) ho
  rwa [valuation_low hp hk hle ho.pow hs' hB]

private theorem sign_three {a : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    UniformSign p (3^a) := by
  have h3 : ¬ 3 ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hprime (l : ℕ) (hl : l.Prime) (hld : l ∣ 3^a) : l = 3 :=
    (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp (hl.dvd_of_dvd_pow hld)
  have := hp.one_lt
  by_cases h : 3 ∣ p-1
  · exact Or.inl fun l hl hld => by rw [hprime l hl hld]; exact h
  · exact Or.inr fun l hl hld => by rw [hprime l hl hld]; omega

/-- For ternary degrees neither of the top two nontrivial conductors
admits a prime up to the degree. This includes the ramified prime 3. -/
theorem ternary_cut {a : ℕ} (hp : p.Prime) (hle : p ≤ 3^a)
    (hd : 1 < d) (hdv : d ∣ 3^a)
    (hr : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly (3^a) (denominator (3^a)))) :
    3*d < 3^a ∧ (p^2 ≤ 3^a → 2*d^2 < 3^a) := by
  have hne : p ≠ 3 := by
    intro h3
    subst p
    have : Fact (Nat.Prime 3) := ⟨hp⟩
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h, pow_zero] at hle; exact hp.one_lt.not_ge hle)
    exact no_first_digit hd ha le_rfl (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a))
      (Nat.div_self (Nat.pow_pos hp.pos)) hr
  have hs : UniformSign p d := (sign_three (a := a) hp hne).imp
    (fun h l hl hld => h l hl (hld.trans hdv))
    (fun h l hl hld => h l hl (hld.trans hdv))
  have hodd : Odd (3^a) := (show Odd 3 by decide).pow
  obtain ⟨ht, hb⟩ := conductor_cut (k := 1) hp (by decide) hle
    hd (hodd.of_dvd_nat hdv) (by simpa using hs) hr
  exact ⟨ht (by simpa using hle), fun h => hb.trans_le (cutoff_le hp (by simpa using h))⟩

end Yamamura.Research.SmallPrimeConductor
