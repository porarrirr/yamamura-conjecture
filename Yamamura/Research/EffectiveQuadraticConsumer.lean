module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Effective nonsquare-degree consumer, keeping the two analytic inputs explicit. -/

@[expose] public section

namespace Yamamura.Research.EffectiveQuadraticConsumer

open Finset Real
open scoped ArithmeticFunction Chebyshev

/-- For positive squarefree `d=1 mod 4`, `Jacobi(k,d)` is the real quadratic
character, including the supplementary value at two. -/
noncomputable def quadPsi (d : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Ioc 0 ⌊x⌋₊, (1 + (jacobiSym (k : ℤ) d : ℝ)) * ArithmeticFunction.vonMangoldt k

/-- The weaker constant 24 is enough; the externally verified Schoenfeld
statement has denominator `8π`, and applies already from 73.2. -/
def RationalEstimate : Prop :=
  ∀ x : ℝ, 100 ≤ x → |ψ x - x| ≤ √x * (log x)^2 / 24

/-- A sufficient relaxed form of Grenié–Molteni Corollary 1.2, Eq. (1.5),
after the real quadratic prime sum has been identified. This is a hypothesis,
not an analytic theorem of this module. -/
def QuadraticEstimate : Prop :=
  ∀ d : ℕ, Squarefree d → 1 < d → d % 4 = 1 →
    ∀ x : ℝ, 100 ≤ x →
      |quadPsi d x - x| ≤ √x * (((log x)/6 + 2) * log d + (log x)^2/12 + 4)

theorem rationalEstimate_of_schoenfeld
    (h : ∀ x : ℝ, (73.2 : ℝ) ≤ x → |ψ x - x| < √x * (log x)^2 / (8 * π)) :
    RationalEstimate := by
  intro x hx
  have hp : (24 : ℝ) ≤ 8*π := by linarith [Real.pi_gt_three]
  exact (h x (by linarith)).le.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hp)

theorem quadraticEstimate_of_grenieMolteni
    (h : ∀ d : ℕ, Squarefree d → 1 < d → d % 4 = 1 →
      ∀ x : ℝ, 100 ≤ x →
        |quadPsi d x - x| ≤ √x * (((log x)/(2*π) + 2) * log d + ((log x)^2/(8*π)+2)*2)) :
    QuadraticEstimate := by
  intro d hd h1 h4 x hx
  have hlog : 0 ≤ log x := log_nonneg (by linarith)
  have hdlog : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast h1.le)
  have h6 : (6 : ℝ) ≤ 2*π := by linarith [Real.pi_gt_three]
  have h24 : (24 : ℝ) ≤ 8*π := by linarith [Real.pi_gt_three]
  have ha := div_le_div_of_nonneg_left hlog (by norm_num : (0:ℝ)<6) h6
  have hb := div_le_div_of_nonneg_left (sq_nonneg (log x)) (by norm_num : (0:ℝ)<24) h24
  refine (h d hd h1 h4 x hx).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right ha hdlog, hb]

noncomputable def errorShape (t : ℝ) : ℝ :=
  (12/7)*(t^2/3 + 2*t+4)+4*t

/-- An exact cutoff, avoiding a numerical derivative or a decimal margin at
53,667. The scaling argument uses only the tangent bound for the exponential. -/
theorem cutoff (x : ℝ) (hx : 131072 ≤ x) : errorShape (log x) < √x/2 := by
  let b : ℝ := 131072
  let L := log x
  let L₀ := log b
  let r := exp ((L-L₀)/4)
  have hb : 0 < b := by norm_num [b]
  have hx0 : 0 < x := by linarith
  have hh : L₀ ≤ L := log_le_log hb hx
  have hbase : L₀ = 17 * log 2 := by
    change log (131072 : ℝ) = 17 * log 2
    rw [show (131072 : ℝ) = 2^17 by norm_num, Real.log_pow]
    norm_num
  have hL0low : 4 ≤ L₀ := by linarith [Real.log_two_gt_d9]
  have hL0up : L₀ ≤ 119/10 := by linarith [Real.log_two_lt_d9]
  have hr : 1 ≤ r := by
    change 1 ≤ exp ((L-L₀)/4)
    rw [← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have hup : L ≤ (119/10)*r := by
    have hh' : 1+(L-L₀)/4 ≤ r := by simpa only [add_comm (1 : ℝ), r] using Real.add_one_le_exp ((L-L₀)/4)
    have hA : L ≤ L₀*r := by
      nlinarith only [mul_nonneg (show 0 ≤ L₀-4 by linarith) (sub_nonneg.mpr hr), hh']
    exact hA.trans (mul_le_mul_of_nonneg_right hL0up (by linarith))
  have hL : 0 ≤ L := by linarith
  have hrs : 1 ≤ r^2 := by nlinarith [sq_nonneg (r-1)]
  have hrr : r ≤ r^2 := by nlinarith [sq_nonneg (r-1)]
  have hu2 : L^2 ≤ (119/10)^2*r^2 := by
    have ht := sq_le_sq' (show -(119/10*r) ≤ L by linarith) hup
    simpa only [mul_pow] using ht
  have hu1 : L ≤ (119/10)*r^2 := hup.trans (mul_le_mul_of_nonneg_left hrr (by norm_num))
  have he : errorShape L ≤ errorShape (119/10)*r^2 := by
    unfold errorShape
    nlinarith only [hu2, hu1, hrs]
  have hsbase : errorShape (119/10) < √b / 2 := by
    have hsq : (1792/5 : ℝ) < √b := by
      apply (Real.lt_sqrt (by norm_num)).mpr
      norm_num [b]
    norm_num [errorShape]
    linarith
  have sr (y : ℝ) (hy : 0 < y) : √y = exp (log y / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hy]
    congr 1
    ring
  have hscale : r^2 * √b = √x := by
    rw [sr b hb, sr x hx0]
    change exp ((L-L₀)/4)^2 * exp (L₀/2) = exp (L/2)
    rw [← Real.exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  refine he.trans_lt ?_
  calc
    _ < (√b/2)*r^2 := mul_lt_mul_of_pos_right hsbase (by linarith)
    _ = _ := by rw [← hscale]; ring

private theorem psi_bound_up_to (h : RationalEstimate) {x y : ℝ}
    (hy : 100 ≤ y) (hyx : y ≤ x) :
    |ψ y - y| ≤ √y * ((log x)^2 / 24) := by
  have hl : 0 ≤ log y := log_nonneg (by linarith)
  have hL : log y ≤ log x := log_le_log (by linarith) hyx
  have hh := sq_le_sq' (show -log x ≤ log y by linarith) hL
  refine (h y hy).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by norm_num)) (sqrt_nonneg y)

private theorem quad_bound_up_to (h : QuadraticEstimate) {d : ℕ} {x y : ℝ}
    (hd : Squarefree d) (h1 : 1 < d) (h4 : d % 4 = 1) (hdx : (d:ℝ) ≤ x)
    (hy : 100 ≤ y) (hyx : y ≤ x) :
    |quadPsi d y - y| ≤ √y * ((log x)^2/4 + 2*log x + 4) := by
  have hl : 0 ≤ log y := log_nonneg (by linarith)
  have hL : log y ≤ log x := log_le_log (by linarith) hyx
  have hdx' : log (d:ℝ) ≤ log x := log_le_log (by exact_mod_cast (show 0 < d by omega)) hdx
  have hlogd : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast h1.le)
  have hh := sq_le_sq' (show -log x ≤ log y by linarith) hL
  have hh' := mul_le_mul (show log y/6+2 ≤ log x/6+2 by linarith) hdx' hlogd (by linarith)
  refine (h d hd h1 h4 y hy).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg y))
  nlinarith only [hh, hh']

/-- The two estimates exclude a split-only dyadic interval above the
stated cutoff. The final input is the algebraic comparison of prime sums. -/
theorem no_split_dyadic_increment (hψ : RationalEstimate) (hχ : QuadraticEstimate)
    {d : ℕ} (hd : Squarefree d) (h1 : 1 < d) (h4 : d % 4 = 1)
    (x : ℝ) (hx : 131072 ≤ x) (hdx : (d:ℝ) ≤ x) :
    ¬ 2 * (θ x - θ (x/2)) ≤ quadPsi d x - quadPsi d (x/2) := by
  intro hsplit
  let L := log x
  let s := √x
  let t := √(x/2)
  let A := L^2/24
  let B := L^2/4 + 2*L + 4
  have hs : 0 < s := sqrt_pos.mpr (by linarith)
  have ht : t ≤ (5/7)*s := by
    change √(x/2) ≤ (5/7)*√x
    rw [Real.sqrt_div (by linarith : 0 ≤ x)]
    have h2 : (7/5 : ℝ) ≤ √2 := by
      exact ((Real.lt_sqrt (by norm_num)).mpr (by norm_num : (7/5 : ℝ)^2 < 2)).le
    apply (div_le_iff₀ (by positivity : 0 < √(2:ℝ))).mpr
    have q := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (5/7 : ℝ)*√x by positivity)
    nlinarith only [q]
  have hE : 0 ≤ B+2*A := by
    have hL : 0 ≤ L := log_nonneg (by linarith)
    dsimp [B,A]
    positivity
  have hE' := mul_le_mul_of_nonneg_right ht hE
  have hpa := (abs_le.mp (psi_bound_up_to hψ (show 100 ≤ x by linarith) le_rfl)).1
  have hpb := (abs_le.mp (psi_bound_up_to hψ (show 100 ≤ x/2 by linarith) (show x/2 ≤ x by linarith))).2
  have hqa := (abs_le.mp (quad_bound_up_to hχ hd h1 h4 hdx (show 100 ≤ x by linarith) le_rfl)).2
  have hqb := (abs_le.mp (quad_bound_up_to hχ hd h1 h4 hdx (show 100 ≤ x/2 by linarith) (show x/2 ≤ x by linarith))).1
  have hθ := Chebyshev.psi_sub_theta_le (show 1 ≤ x by linarith)
  have hθ' := Chebyshev.theta_le_psi (x/2)
  change -(s*A) ≤ ψ x-x at hpa
  change ψ (x/2)-x/2 ≤ t*A at hpb
  change quadPsi d x-x ≤ s*B at hqa
  change -(t*B) ≤ quadPsi d (x/2)-x/2 at hqb
  change ψ x - θ x ≤ 2*s*L at hθ
  have hm : x/2 ≤ s*(B+2*A+4*L) + t*(B+2*A) := by
    linarith only [hpa,hpb,hqa,hqb,hθ,hθ',hsplit]
  have hm' : x/2 ≤ s*errorShape L := by
    unfold errorShape
    dsimp [A,B] at hm hE'
    linarith only [hm,hE']
  have hcontr := mul_lt_mul_of_pos_left (cutoff x hx) hs
  change s*errorShape L < s*(s/2) at hcontr
  have hs2 : s^2=x := sq_sqrt (by linarith)
  nlinarith only [hcontr, hm', hs2]

private theorem sum_delta (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Ioc 0 b, f k) - (∑ k ∈ Ioc 0 a, f k) = ∑ k ∈ Ioc a b, f k := by
  linarith only [Finset.sum_Ioc_consecutive f (Nat.zero_le a) hab]

private theorem theta_quad_increment_of_split (d n : ℕ) (hn : ¬ n.Prime)
    (hsplit : ∀ p : ℕ, p.Prime → (n:ℝ)/2 < p → p < n → jacobiSym (p:ℤ) d = 1) :
    2 * (θ (n:ℝ) - θ ((n:ℝ)/2)) ≤ quadPsi d n - quadPsi d ((n:ℝ)/2) := by
  let a := ⌊(n:ℝ)/2⌋₊
  have ha : a ≤ n := by
    have hhalf : (n:ℝ)/2 ≤ n := by
      have h0 : 0 ≤ (n:ℝ) := by positivity
      linarith
    have h := Nat.floor_le_floor hhalf
    simpa [a] using h
  unfold Chebyshev.theta quadPsi
  simp only [Nat.floor_natCast, Finset.sum_filter]
  change 2*((∑ k ∈ Ioc 0 n, if k.Prime then log k else 0) -
      (∑ k ∈ Ioc 0 a, if k.Prime then log k else 0)) ≤ _
  rw [sum_delta _ ha, sum_delta _ ha, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  by_cases hp : k.Prime
  · obtain ⟨hal, hku⟩ := Finset.mem_Ioc.mp hk
    have hkn : k < n := lt_of_le_of_ne hku (fun h => hn (h ▸ hp))
    have hkhalf : (n:ℝ)/2 < k := (Nat.floor_lt (by positivity)).mp hal
    rw [ite_eq_left hp, hsplit k hp hkhalf hkn, Int.cast_one,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring_nf
    exact le_rfl
  · rw [ite_eq_right hp, mul_zero]
    have hj : (-1 : ℤ) ≤ jacobiSym (k:ℤ) d := by
      rcases jacobiSym.trichotomy (k:ℤ) d with h|h|h <;> omega
    have hjr : (-1 : ℝ) ≤ (jacobiSym (k:ℤ) d : ℝ) := by exact_mod_cast hj
    exact mul_nonneg (by linarith) ArithmeticFunction.vonMangoldt_nonneg

private theorem no_near_half_divisor {p n : ℕ} (hhalf : (n:ℝ)/2 < p)
    (hpn : p < n) : ¬ p ∣ n := by
  rintro ⟨k, rfl⟩
  have h₂ : p*k < p*2 := by
    rw [Nat.cast_mul] at hhalf
    exact_mod_cast (show (p:ℝ)*k < p*2 by linarith)
  have hk : k < 2 := Nat.lt_of_mul_lt_mul_left h₂
  interval_cases k <;> simp at hpn

/-- Effective existence of a negative Legendre/Jacobi character in the open
dyadic interval. This keeps both explicit analytic estimates as hypotheses. -/
theorem exists_negative_quadratic_character (hψ : RationalEstimate) (hχ : QuadraticEstimate)
    {d n : ℕ} (hd : Squarefree d) (h1 : 1 < d) (h4 : d % 4 = 1)
    (hn : 131072 ≤ n) (hnp : ¬ n.Prime) (hdn : d ∣ n) :
    ∃ p : ℕ, p.Prime ∧ (n:ℝ)/2 < p ∧ p < n ∧ jacobiSym (d:ℤ) p = -1 := by
  by_contra! hnex
  have hdn' : (d:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (by omega) hdn
  apply no_split_dyadic_increment hψ hχ hd h1 h4 (n:ℝ) (by exact_mod_cast hn) hdn'
  apply theta_quad_increment_of_split d n hnp
  intro p hp hhalf hpn
  have hp2 : p ≠ 2 := by
    have h := (show (131072:ℝ) ≤ n by exact_mod_cast hn)
    intro h2
    rw [h2] at hhalf
    norm_num at hhalf
    linarith
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four h4 (hp.odd_of_ne_two hp2)]
  have hnz : ¬ p ∣ d := fun h => no_near_half_divisor hhalf hpn (h.trans hdn)
  have hfact : Fact p.Prime := ⟨hp⟩
  have hl : legendreSym p (d:ℤ) ≠ 0 := by
    rw [ne_eq, legendreSym.eq_zero_iff, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact hnz
  rw [jacobiSym.legendreSym.to_jacobiSym] at hl
  rcases jacobiSym.trichotomy (d:ℤ) p with h|h|h
  · contradiction
  · exact h
  · exact False.elim (hnex p hp hhalf hpn h)

/-- A positive nonsquare degree congruent to one modulo four has a genuine
real quadratic squarefree kernel in the same congruence class. -/
theorem squarefree_kernel {n : ℕ} (hn : 0 < n) (h4 : n % 4 = 1) (hns : ¬ IsSquare n) :
    ∃ d s : ℕ, 1 < d ∧ 0 < s ∧ n = s^2*d ∧ Squarefree d ∧ d % 4 = 1 := by
  obtain ⟨d,s,hd,hs,hds,hfree⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hd1 : 1 < d := by
    by_contra! h
    have hd' : d=1 := by omega
    rw [hd', mul_one] at hds
    exact hns ⟨s, by simpa only [pow_two] using hds.symm⟩
  have hsq : (s^2)%4 = 0 ∨ (s^2)%4 = 1 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt s (by decide : 0 < 4)
    interval_cases s%4 <;> decide
  have hds4 := h4
  rw [← hds, Nat.mul_mod] at hds4
  rcases hsq with h|h
  · rw [h, zero_mul, Nat.zero_mod] at hds4
    contradiction
  · rw [h, one_mul, Nat.mod_mod] at hds4
    exact ⟨d,s,hd1,hs,hds.symm,hfree,hds4⟩

/-- An effective first-band witness for every composite nonsquare degree above
the cutoff, given the two explicitly stated analytic inputs. -/
theorem exists_first_band_witness (hψ : RationalEstimate) (hχ : QuadraticEstimate)
    {n : ℕ} (hn : 131072 ≤ n) (h4 : n % 4 = 1) (hnp : ¬ n.Prime) (hns : ¬ IsSquare n) :
    ∃ p : ℕ, p.Prime ∧ n < 2*p ∧ p < n ∧ ¬ IsSquare (n : ZMod p) := by
  obtain ⟨d,s,hd,hs,hds,hfree,hd4⟩ := squarefree_kernel (by omega : 0 < n) h4 hns
  have hdn : d ∣ n := hds ▸ dvd_mul_left d (s^2)
  obtain ⟨p,hp,hhalf,hpn,hc⟩ := exists_negative_quadratic_character hψ hχ hfree hd hd4 hn hnp hdn
  have hpdiv : ¬ p ∣ n := no_near_half_divisor hhalf hpn
  have hps : ¬ p ∣ s := by
    intro h
    apply hpdiv
    rw [hds]
    exact (dvd_pow h (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have hnp2 : n < 2*p := by
    exact_mod_cast (show (n:ℝ) < 2*(p:ℝ) by linarith)
  let _ : Fact p.Prime := ⟨hp⟩
  have hs0 : ((s:ℤ) : ZMod p) ≠ 0 := by
    rwa [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
  have ht : (n : ℤ) = (s:ℤ)^2 * (d:ℤ) := by exact_mod_cast hds
  have hc' : jacobiSym (n:ℤ) p = -1 := by
    rw [ht, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.mul, legendreSym.sq_one' p hs0,
      jacobiSym.legendreSym.to_jacobiSym, hc, one_mul]
  exact ⟨p,hp,hnp2,hpn,by simpa only [Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hc'⟩

end Yamamura.Research.EffectiveQuadraticConsumer
