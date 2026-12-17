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

variable {p d D m n r : ℕ}

def UniformSign (p d : ℕ) : Prop :=
  (∀ l : ℕ, l.Prime → l ∣ d → l ∣ p - 1) ∨
  (∀ l : ℕ, l.Prime → l ∣ d → l ∣ p + 1)

private theorem twice_le {a b : ℕ} (ha : Odd a) (hb : Even b)
    (hb' : 0 < b) (hab : a ∣ b) : 2*a ≤ b := by
  have h2 : 2 ∣ b := even_iff_two_dvd.mp hb
  exact Nat.le_of_dvd hb' (ha.coprime_two_left.mul_dvd_of_dvd_of_dvd h2 hab)

private theorem power_bound (hp : p.Prime) (hp2 : 2 < p)
    (hd : Odd d) (hdD : D ∣ d) (hD : 1 < D)
    (hs : ∀ l : ℕ, l.Prime → l ∣ d → l ∣ r)
    (hr1 : 1 < r) (hpr : p.Coprime r)
    (hret : D ∣ p ^ orderOf (ZMod.unitOfCoprime p hpr) - 1)
    (hu : r ∣ p-1 ∨ r ∣ p+1) :
    2*D < p * orderOf (ZMod.unitOfCoprime p hpr) ∧
    4*D^2 < p^2 * orderOf (ZMod.unitOfCoprime p hpr) := by
  have : Fact p.Prime := ⟨hp⟩
  let g := orderOf (ZMod.unitOfCoprime p hpr)
  have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hDo : Odd D := hd.of_dvd_nat hdD
  change D ∣ p^g - 1 at hret
  change 2*D < p*g ∧ 4*D^2 < p^2*g
  rcases hu with hu|hu
  · have hg1 : g = 1 := Nat.eq_one_of_dvd_one ((order_test hpr 1).mpr (by simpa using hu))
    rw [hg1, pow_one] at hret
    have h := twice_le hDo (even_iff_two_dvd.mpr (by omega)) (by omega) hret
    rw [hg1, mul_one, mul_one]
    exact ⟨by omega, by nlinarith [Nat.pow_lt_pow_left (show 2*D < p by omega) (by decide : 2 ≠ 0)]⟩
  · have hc : D.Coprime (p-1) := by
      apply Nat.coprime_of_dvd'
      intro l hl hld hlp
      have hplus := (hs l hl (hld.trans hdD)).trans hu
      have h2 : l ∣ 2 := by
        have := Nat.dvd_sub hplus hlp
        rwa [show p+1-(p-1) = 2 by omega] at this
      have hn := hDo.of_dvd_nat hld
      exact False.elim ((by decide : ¬ Odd 2) ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2 ▸ hn))
    have hmul : p^2 - 1 = (p-1)*(p+1) := by
      have hpe : p = p-1+1 := by omega
      set a := p-1
      rw [hpe, show (a+1)^2 = a*(a+1+1)+1 by ring, Nat.add_sub_cancel]
    have hg2 : g ∣ 2 := (order_test hpr 2).mpr (by
      rw [hmul]
      exact dvd_mul_of_dvd_right hu _)
    have h2 : g = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hg2 with h|h
      · rw [h, pow_one] at hret
        exact False.elim (Nat.ne_of_gt hD (Nat.eq_one_of_dvd_coprimes hc (dvd_refl _) hret))
      · exact h
    rw [h2, hmul] at hret
    have hD' := hc.dvd_of_dvd_mul_left hret
    have hc' := twice_le hDo (even_iff_two_dvd.mpr (by omega)) (by omega) hD'
    have h3 : 3 ≤ D := by rw [Nat.odd_iff] at hDo; omega
    have h5 : 5 ≤ p := by omega
    rw [h2]
    exact ⟨by omega, by nlinarith [Nat.pow_le_pow_left hc' 2]⟩

/-- If p has a common sign at all primes of d, then it does not
occur at the top. If p² ≤ n, it cannot even occur when 2d² ≥ n. -/
theorem conductor_cut (hp : p.Prime) (hn : p ≤ n) (hd : 1 < d) (ho : Odd d)
    (hs : UniformSign p d)
    (hres : (p : ℤ) ∣ (cyclotomic d ℤ).resultant (integralPoly n (denominator n))) :
    d < n ∧ (p^2 ≤ n → 2*d^2 < n) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero d := ⟨by omega⟩
  have hp1 := hp.one_lt
  obtain ⟨r, hr, hr1, hsup, hpm⟩ :
      ∃ r : ℕ, r ∣ d ∧ 1 < r ∧ (∀ l : ℕ, l.Prime → l ∣ d → l ∣ r) ∧
        (r ∣ p-1 ∨ r ∣ p+1) := by
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hd.ne'
    have hgl (a : ℕ) (ha : l ∣ a) := Nat.lt_of_lt_of_le hl.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left a ho.pos) (Nat.dvd_gcd hld ha))
    rcases hs with hs|hs
    · exact ⟨_, Nat.gcd_dvd_left d (p-1), hgl _ (hs l hl hld),
        fun q hq h => Nat.dvd_gcd h (hs q hq h), Or.inl (Nat.gcd_dvd_right ..)⟩
    · exact ⟨_, Nat.gcd_dvd_left d (p+1), hgl _ (hs l hl hld),
        fun q hq h => Nat.dvd_gcd h (hs q hq h), Or.inr (Nat.gcd_dvd_right ..)⟩
  have hc : p.Coprime d := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hdv := hsup p hp h
    rcases hpm with hpm|hpm
    · exact (Nat.lt_irrefl p) ((Nat.le_of_dvd (by omega : 0 < p-1) (hdv.trans hpm)).trans_lt
        (by omega))
    · exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr
        (hdv.trans hpm)))
  let e := Nat.log p n
  have he : 0 < e := Nat.log_pos hp1 hn
  have hl : p^e ≤ n := Nat.pow_log_le_self _ (by omega)
  have hu : n < p^(e+1) := Nat.lt_pow_succ_log_self hp1 n
  have hp2 : 2 < p := by
    have hb : n / p^e < p := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.pos), mul_comm]
      rwa [pow_succ] at hu
    have hf := actual_order_lt hd hc he hl hu hres
    have hf' := orderOf_pos (ZMod.unitOfCoprime p hc)
    omega
  obtain ⟨w, D, hw, hed, hrD, hret, hF, hcap⟩ :=
    actual_relative_degree hd ho hc hr hr1 hsup he hl hu hres
  have hdD : D ∣ d := ⟨w, hed⟩
  have hD := hr1.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdD ho.pos) hrD)
  let g := orderOf (ZMod.unitOfCoprime p (hc.of_dvd_right hr))
  obtain ⟨hlin, hsq⟩ := power_bound hp hp2 ho hdD hD hsup hr1 (hc.of_dvd_right hr) hret hpm
  rw [hF] at hcap
  have bound {i : ℕ} (hi : i ≤ e) : p^i * g * w^2 ≤ 2*n := by
    calc
      p^i * g * w^2 ≤ p^e * g * w^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hi))
      _ = p^e * (w*g) * w := by ring
      _ ≤ 2*n := hcap
  constructor
  · have h := bound (i := 1) he
    rw [pow_one] at h
    have hl' : 2*d < 2*n := calc
      2*d = 2*D*w := by rw [hed, mul_assoc]
      _ < p*g*w := Nat.mul_lt_mul_of_pos_right hlin hw
      _ ≤ p*g*w^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) w)
      _ ≤ 2*n := h
    omega
  · intro hpw
    have h := bound (Nat.le_log_of_pow_le hp1 hpw)
    have hl' : 4*d^2 < 2*n := calc
      4*d^2 = 4*D^2*w^2 := by rw [hed, mul_pow, mul_assoc]
      _ < p^2*g*w^2 := Nat.mul_lt_mul_of_pos_right hsq (by positivity)
      _ ≤ 2*n := h
    omega

/-- The degree and constant term of the integral polynomial stay fixed. -/
noncomputable def low (n : ℕ) : ℤ :=
  ∏ d ∈ (n.divisors.erase 1).filter (fun d => 2*d^2 < n),
    (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

/-- Removing all conductors with 2d² ≥ n leaves the whole valuation,
including its multiplicity, unchanged at every such prime. -/
theorem valuation_low (hp : p.Prime) (hn : p^2 ≤ n) (ho : Odd n) (hs : UniformSign p n) :
    (conductorProduct n).natAbs.factorization p = (low n).natAbs.factorization p := by
  let S := n.divisors.erase 1
  let R := fun d : ℕ => (cyclotomic d ℤ).resultant (integralPoly n (denominator n))
  let H := ∏ d ∈ S.filter (fun d => ¬ 2*d^2 < n), R d
  have hEq : conductorProduct n = low n * H :=
    (prod_filter_mul_prod_filter_not S (fun d => 2*d^2 < n) R).symm
  have hH : ¬ p ∣ H.natAbs := by
    rw [← Int.natCast_dvd]
    intro h
    obtain ⟨d, hd, hdv⟩ := (Nat.prime_iff_prime_int.mp hp).exists_mem_finset_dvd h
    obtain ⟨hm, hge⟩ := mem_filter.mp hd
    obtain ⟨hne, hd'⟩ := mem_erase.mp hm
    have hdn := (Nat.mem_divisors.mp hd').1
    have hpos := Nat.pos_of_dvd_of_pos hdn ho.pos
    have hu : UniformSign p d := hs.imp
      (fun ha l hl hld => ha l hl (hld.trans hdn))
      (fun ha l hl hld => ha l hl (hld.trans hdn))
    exact hge ((conductor_cut hp ((Nat.le_self_pow (by decide) p).trans hn)
      (by omega) (ho.of_dvd_nat hdn) hu hdv).2 hn)
  rw [hEq, Int.natAbs_mul]
  by_cases hl : (low n).natAbs = 0
  · simp [hl]
  have h0 : H.natAbs ≠ 0 := by intro h; exact hH (h ▸ dvd_zero _)
  rw [Nat.factorization_mul hl h0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hH, add_zero]

/-- One surviving odd valuation in the low product is sufficient,
including when it occurs in several of those low factors. -/
theorem symmetric_of_low (hm : 3 ≤ m) (ho : Odd m) (hp : p.Prime)
    (hle : p ≤ m) (hs : UniformSign p m)
    (h : Odd ((low (m^2)).natAbs.factorization p)) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  have hs' : UniformSign p (m^2) := hs.imp
    (fun ha l hl hld => ha l hl (hl.dvd_of_dvd_pow hld))
    (fun ha l hl hld => ha l hl (hl.dvd_of_dvd_pow hld))
  apply (OddSquare.galois_iff hm).mpr
  apply discr_not_isSquare_of_odd_conductorProduct (p := p) (pow_two m) ho
  rwa [valuation_low hp (Nat.pow_le_pow_left hle 2) ho.pow hs']

/-- At a power of three the sign condition is automatic away from 3. -/
theorem ternary_valuation {a : ℕ} (hp : p.Prime) (hne : p ≠ 3) (hle : p^2 ≤ 3^a) :
    (conductorProduct (3^a)).natAbs.factorization p =
      (low (3^a)).natAbs.factorization p := by
  have h3 : ¬ 3 ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  apply valuation_low hp hle (show Odd 3 by decide).pow
  have hprime (l : ℕ) (hl : l.Prime) (hld : l ∣ 3^a) : l = 3 :=
    (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp (hl.dvd_of_dvd_pow hld)
  have := hp.one_lt
  by_cases h : 3 ∣ p-1
  · exact Or.inl fun l hl hld => by rw [hprime l hl hld]; exact h
  · exact Or.inr fun l hl hld => by rw [hprime l hl hld]; omega

end Yamamura.Research.SmallPrimeConductor
