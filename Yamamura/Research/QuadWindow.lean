module

public import Yamamura.Research.EffectiveGrhNonsquare
public import Yamamura.Research.QuadraticPrimeSumCharacter
import all Yamamura.Research.EffectiveGrhNonsquare
import Mathlib.Tactic.FieldSimp

/-! # The three-scale first-band witness criterion

A beta(2,2) kernel cancels all terms below n/2 exactly at scales n, 3n/4 and n/2.
A single prime-power injection and elementary Chebyshev bound control higher powers.
The analytic estimate is an ordinary argument in this independent module.
-/

@[expose] public section
namespace Yamamura.Research.QuadWindow
noncomputable section
open Finset Real EffectiveQuadraticConsumer
open scoped ArithmeticFunction.vonMangoldt

/-- A strict first-band witness, also allowing prime degrees n. -/
def FirstBand (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧ ¬ IsSquare (n : ZMod p)

/-- The beta(2,2) kernel in OrdinaryProgressionBounds. -/
def Q (t : ℝ) : ℝ := if 0 < t ∧ t ≤ 1 then t * (1-t) else 0

/-- Difference of the ordinary and Jacobi-twisted smoothed von Mangoldt sums. -/
def Delta (d : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 ⌊x⌋₊, (1 - (jacobiSym (k : ℤ) d : ℝ)) * Λ k * Q (k / x)

/-- A three-scale combination vanishing on the whole lower half. -/
def window (n k : ℕ) : ℝ :=
  Q ((k : ℝ) / n) - 9/8 * Q (k / (3 * (n : ℝ) / 4)) + 1/4 * Q (k / ((n : ℝ) / 2))

def mass (d n : ℕ) : ℝ :=
  Delta d n - 9/8 * Delta d (3 * (n : ℝ) / 4) + 1/4 * Delta d ((n : ℝ)/2)

theorem q_bounds (t : ℝ) : 0 ≤ Q t ∧ Q t ≤ 1/4 := by
  unfold Q
  split
  · next h => constructor <;> nlinarith [h.1,h.2,sq_nonneg (2*t-1)]
  · norm_num

theorem window_le (n k : ℕ) : window n k ≤ 5/16 := by
  unfold window
  linarith [(q_bounds ((k : ℝ) / n)).2, (q_bounds (k / (3 * (n : ℝ) / 4))).1,
    (q_bounds (k / ((n : ℝ) / 2))).2]

theorem window_zero {n k : ℕ} (hk : 0 < k) (hl : 2*k ≤ n ∨ n ≤ k)
    (hn : 0 < n) : window n k = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold window Q
  rcases hl with h|h
  · have hh : 2 * (k : ℝ) ≤ n := by exact_mod_cast h
    rw [ite_eq_left ⟨by positivity, (div_le_one hn').mpr (by linarith)⟩,
        ite_eq_left ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩,
        ite_eq_left ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩]
    field_simp
    ring
  · have hh : (n : ℝ) ≤ k := by exact_mod_cast h
    rw [ite_eq_right (show ¬ (0 < (k : ℝ)/(3*n/4) ∧ (k : ℝ)/(3*n/4) ≤ 1) from
          fun h' => by linarith [(div_le_one (by positivity)).mp h'.2]),
        ite_eq_right (show ¬ (0 < (k : ℝ)/(n/2) ∧ (k : ℝ)/(n/2) ≤ 1) from
          fun h' => by linarith [(div_le_one (by positivity)).mp h'.2])]
    split
    · next h' =>
      have he : (k : ℝ) = n := le_antisymm ((div_le_one hn').mp h'.2) hh
      rw [he, div_self hn'.ne']
      ring
    · ring

theorem delta_extend (d n : ℕ) {x : ℝ} (hx : 0 < x) (hle : x ≤ n) :
    Delta d x = ∑ k ∈ Icc 1 n, (1 - (jacobiSym (k : ℤ) d : ℝ)) * Λ k * Q (k / x) := by
  apply sum_subset
  · intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨hk1, by exact_mod_cast ((Nat.le_floor_iff hx.le).mp hk2).trans hle⟩
  intro k hk hkn
  have hkn' : ⌊x⌋₊ < k := lt_of_not_ge (fun h' => hkn (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,h'⟩))
  have hlt : x < (k : ℝ) := Nat.lt_of_floor_lt hkn'
  rw [Q,ite_eq_right (fun h => (not_le.mpr hlt) ((div_le_one hx).mp h.2)),mul_zero]

theorem mass_eq (d n : ℕ) (hn : 0 < n) :
    mass d n = ∑ k ∈ Icc 1 n, (1 - (jacobiSym (k : ℤ) d : ℝ)) * Λ k * window n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mass, delta_extend d n hn' le_rfl, delta_extend d n (x := 3 * (n : ℝ) / 4)
    (by positivity) (by linarith), delta_extend d n (x := (n : ℝ)/2) (by positivity) (by linarith),
    mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by unfold window; ring

/-! Prime-power injection adapted from #321. -/

private theorem nonprime_power {k : ℕ} (h : IsPrimePow k) (hp : ¬ k.Prime) :
    ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ p^a = k := by
  obtain ⟨p,a,hp',ha,he⟩ := (isPrimePow_nat_iff k).mp h
  refine ⟨p,a,hp',?_,he⟩
  by_contra! hlt
  have : a = 1 := by omega
  subst a
  simp only [pow_one] at he
  exact hp (he ▸ hp')

def support (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter fun k =>
    n < 2*k ∧ k < n ∧ ¬ k.Prime ∧ IsPrimePow k

private theorem support_data {n k : ℕ} (hk : k ∈ support n) :
    k ≤ n ∧ n < 2*k ∧ k < n ∧ ¬ k.Prime ∧ IsPrimePow k := by
  classical
  unfold support at hk
  have h := mem_filter.mp hk
  exact ⟨(mem_Icc.mp h.1).2,h.2⟩

private theorem support_rep {n k : ℕ} (hk : k ∈ support n) :
    ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ p^a = k ∧ p = k.minFac := by
  have h := support_data hk
  obtain ⟨p,a,hp,ha,he⟩ := nonprime_power h.2.2.2.2 h.2.2.2.1
  refine ⟨p,a,hp,ha,he,?_⟩
  rw [← he, hp.pow_minFac (by omega)]

theorem support_theta (n : ℕ) : ∑ k ∈ support n, Λ k ≤ Chebyshev.theta √(n : ℝ) := by
  classical
  have hinj : (↑(support n) : Set ℕ).InjOn Nat.minFac := by
    intro j hj k hk heq
    have hj' : j ∈ support n := hj
    have hk' : k ∈ support n := hk
    obtain ⟨p,a,hp,ha,hja,hjp⟩ := support_rep hj'
    obtain ⟨q,b,hq,hb,hkb,hkq⟩ := support_rep hk'
    have hpq : p = q := hjp.trans (heq.trans hkq.symm)
    rw [← hpq] at hq hkb
    have hjdata := support_data hj'
    have hkdata := support_data hk'
    rcases lt_trichotomy a b with hab | hab | hab
    · have hpow : p^(a+1) ≤ p^b := Nat.pow_le_pow_right hp.pos (by omega)
      rw [pow_succ,hja,hkb] at hpow
      have htwo : 2 ≤ p := hp.two_le
      have hmul : 2*j ≤ j*p := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left j htwo
      omega
    · exact hja.symm.trans (by simpa [hab] using hkb)
    · have hpow : p^(b+1) ≤ p^a := Nat.pow_le_pow_right hp.pos (by omega)
      rw [pow_succ,hkb,hja] at hpow
      have htwo : 2 ≤ p := hp.two_le
      have hmul : 2*k ≤ k*p := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k htwo
      omega

  calc
    _ = ∑ k ∈ support n, log (k.minFac : ℝ) := by
      refine sum_congr rfl (fun k hk => ?_)
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left (support_data hk).2.2.2.2]
    _ = ∑ p ∈ (support n).image Nat.minFac, log (p : ℝ) := (sum_image (f := fun p : ℕ => log (p : ℝ)) hinj).symm
    _ ≤ Chebyshev.theta √(n : ℝ) := by
      unfold Chebyshev.theta
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
        obtain ⟨p,a,hp,ha,he,hm⟩ := support_rep hk
        rw [← hm, mem_filter, mem_Ioc, Nat.le_floor_iff (sqrt_nonneg _)]
        have hpow : p^2 ≤ p^a := Nat.pow_le_pow_right hp.pos (by omega)
        have hn := (support_data hk).1
        refine ⟨⟨hp.pos, (le_sqrt (by positivity) (by positivity)).mpr ?_⟩, hp⟩
        exact_mod_cast (by omega : p^2 ≤ n)
      · intro p hp _
        exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)

theorem mass_upper {n d : ℕ} (hn : 0 < n)
    (hsplit : ∀ p : ℕ, p.Prime → n < 2*p → p < n → jacobiSym (p : ℤ) d = 1) :
    mass d n ≤ 5/4 * √(n : ℝ) := by
  classical
  rw [mass_eq d n hn]
  have hzero (k : ℕ) (hk : k ∈ Icc 1 n) (hkn : k ∉ support n) :
      (1 - (jacobiSym (k : ℤ) d : ℝ)) * Λ k * window n k = 0 := by
    by_cases hw : n < 2*k ∧ k < n
    · by_cases hp : k.Prime
      · rw [hsplit k hp hw.1 hw.2]
        norm_num
      have hz : ¬ IsPrimePow k := fun he =>
        hkn (mem_filter.mpr ⟨hk,hw.1,hw.2,hp,he⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hz,mul_zero,zero_mul]
    rw [window_zero (mem_Icc.mp hk).1 (by omega) hn,mul_zero]
  rw [← sum_subset (show support n ⊆ Icc 1 n from filter_subset _ _) hzero]
  calc
    _ ≤ ∑ k ∈ support n, (5/8) * Λ k := by
      refine sum_le_sum (fun k _ => ?_)
      have hlow : 0 ≤ 1 - (jacobiSym (k : ℤ) d : ℝ) := by
        rcases jacobiSym.trichotomy (k : ℤ) d with h|h|h <;> rw [h] <;> norm_num
      have hup : 1 - (jacobiSym (k : ℤ) d : ℝ) ≤ 2 := by
        rcases jacobiSym.trichotomy (k : ℤ) d with h|h|h <;> rw [h] <;> norm_num
      have hv : 0 ≤ Λ k := ArithmeticFunction.vonMangoldt_nonneg
      have h1 := mul_le_mul_of_nonneg_left (window_le n k) (mul_nonneg hlow hv)
      have h2 := mul_le_mul_of_nonneg_right hup hv
      linarith
    _ ≤ 5/4 * √(n : ℝ) := by
      rw [← mul_sum]
      have hk := (support_theta n).trans (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg _))
      have h4 : Real.log 4 ≤ 2 := by
        rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_two_lt_d9]
      linarith [mul_le_mul_of_nonneg_right h4 (sqrt_nonneg (n : ℝ))]

/-- A sufficient single smoothed inequality. No zero-free region is used in the arithmetic layer. -/
def BetaEstimate : Prop :=
  ∀ d : ℕ, 1 < d → Squarefree d → d % 4 = 1 → ∀ x : ℝ, 1 ≤ x →
    |Delta d x - x/6| ≤ (13/50 * log d + 1/4) * √x + log d + 141

theorem log_bound {y : ℝ} (hy : 53667 ≤ y) :
    230 ≤ √y ∧ log y ≤ √y / 20 := by
  have hy0 : 0 < y := by linarith
  have hb : 230 ≤ √y := (le_sqrt (by norm_num) hy0.le).mpr (by linarith)
  have ht := log_le_sub_one_of_pos (show 0 < √y / 2^8 by positivity)
  rw [log_div (by positivity) (by positivity), log_sqrt hy0.le, log_pow] at ht
  norm_num at ht
  exact ⟨hb, by linarith [Real.log_two_lt_d9]⟩

theorem mass_lower (h : BetaEstimate) {d n : ℕ} (hd : 1 < d)
    (hf : Squarefree d) (h4 : d % 4 = 1) (hdn : d ≤ n) (hn : 53667 ≤ n) :
    5/4 * √(n : ℝ) < mass d n := by
  have hnR : (53667 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (1 : ℝ) < d := by exact_mod_cast hd
  have hl0 := Real.log_nonneg hdR.le
  obtain ⟨hb,hlog⟩ := log_bound hnR
  have hld : log d ≤ √(n : ℝ) / 20 :=
    (Real.log_le_log (by linarith) (by exact_mod_cast hdn)).trans hlog
  have hE (x : ℝ) (hx : 1 ≤ x) (hxn : x ≤ n) :
      |Delta d x - x/6| ≤ 13/1000 * n + √(n : ℝ) := by
    apply (h d hd hf h4 x hx).trans
    have ha : (13/50 * log d + 1/4) * √x ≤
        (13/50 * (√(n : ℝ) / 20) + 1/4) * √(n : ℝ) :=
      mul_le_mul (by linarith) (sqrt_le_sqrt hxn) (sqrt_nonneg _) (by positivity)
    have he : √(n : ℝ) ^ 2 = (n : ℝ) := sq_sqrt (by positivity)
    nlinarith
  have h1 := (abs_le.mp (hE n (by linarith) le_rfl)).1
  have h2 := (abs_le.mp (hE (3 * n / 4) (by linarith) (by linarith))).2
  have h3 := (abs_le.mp (hE (n / 2) (by linarith) (by linarith))).1
  have hgap : 230 * √(n : ℝ) ≤ (n : ℝ) := by
    exact (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt (by positivity))
  unfold mass
  linarith

theorem split_of_failure {n d s : ℕ} (hn : 53667 ≤ n) (h4 : d % 4 = 1)
    (hds : n = s^2*d) (hfail : ¬ FirstBand n) :
    ∀ p : ℕ, p.Prime → n < 2*p → p < n → jacobiSym (p : ℤ) d = 1 := by
  intro p hp hl hu
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpn : ¬ p ∣ n := EffectiveGrhNonsquare.not_dvd_of_gt_half_lt hp (by omega) hu
  have hpd : ¬ p ∣ d := fun h => hpn (h.trans (hds ▸ dvd_mul_left d (s^2)))
  have hps : ¬ p ∣ s := by
    intro h
    apply hpn
    rw [hds]
    exact (dvd_pow h (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have hne : jacobiSym (p : ℤ) d ≠ 0 := by
    intro h0
    have h := (jacobiSym.eq_zero_iff.mp h0).2
    rw [Int.gcd_natCast_natCast] at h
    exact h (hp.coprime_iff_not_dvd.mpr hpd)
  rcases jacobiSym.trichotomy (p : ℤ) d with hc|hc|hc
  · contradiction
  · exact hc
  · exfalso
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hpodd h4] at hc
    let : Fact p.Prime := ⟨hp⟩
    have hs0 : ((s:ℤ) : ZMod p) ≠ 0 := by
      rwa [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    have ht : (n : ℤ) = (s:ℤ)^2 * (d:ℤ) := by exact_mod_cast hds
    have hc' : jacobiSym (n:ℤ) p = -1 := by
      rw [ht, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.mul, legendreSym.sq_one' p hs0,
        jacobiSym.legendreSym.to_jacobiSym, hc, one_mul]
    exact hfail ⟨p,hp,by omega,hu,by simpa only [Int.cast_natCast] using
      ZMod.nonsquare_of_jacobiSym_eq_neg_one hc'⟩

theorem firstBand_of_estimate (h : BetaEstimate) {n : ℕ}
    (hn : 53667 ≤ n) (h4 : n % 4 = 1) (hns : ¬ IsSquare n) : FirstBand n := by
  obtain ⟨d,s,hd,hs,hds,hfree,hd4⟩ := squarefree_kernel (by omega : 0 < n) h4 hns
  have hdn : d ∣ n := hds ▸ dvd_mul_left d (s^2)
  have hle := Nat.le_of_dvd (by omega : 0 < n) hdn
  by_contra hfail
  exact (not_lt_of_ge (mass_upper (by omega) (split_of_failure hn hd4 hds hfail)))
    (mass_lower h hd hfree hd4 hle hn)

/-- The analytic witness interface used by the original #252 consumer. -/
theorem effective_of_beta (h : BetaEstimate) :
    EffectiveGrhNonsquare.EffectiveGrhBandOneWitness :=
  fun _ hn h4 _ hns => firstBand_of_estimate h hn h4 hns

/-- There is no composite-degree hypothesis here, even below 53,667. -/
theorem all_firstBand_of_beta (h : BetaEstimate) {n : ℕ}
    (h4 : n % 4 = 1) (hns : ¬ IsSquare n) : FirstBand n := by
  by_cases hn : 53667 ≤ n
  · exact firstBand_of_estimate h hn h4 hns
  exact EffectiveGrhNonsquareFinite.finite_range_band_one_witness n (by omega) h4 hns

end
end Yamamura.Research.QuadWindow
