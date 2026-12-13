module

public import Yamamura.Research.EffectiveGrhNonsquare
import all Yamamura.Research.EffectiveGrhNonsquare

/-! # An explicit first-band lower bound independent of the conductor

This separates the conductor d from the endpoint n in #252. The two
analytic hypotheses are retained verbatim. No claim of GRH is added.
-/

public section
namespace Yamamura.Research.CheapKernel
open Yamamura.Research.EffectiveGrhNonsquare
open scoped Chebyshev ArithmeticFunction.vonMangoldt

private theorem split_interval {n d : ℕ} (hn4 : 4 ≤ n) (hnp : ¬ n.Prime)
    (hall : ∀ p : ℕ, p.Prime → n / 2 < p → p < n → ¬p ∣ d ∧ IsSquare (d : ZMod p)) :
    2 * (Chebyshev.theta n - Chebyshev.theta ((n : ℝ) / 2)) ≤
      psiQuad d n - psiQuad d ((n : ℝ) / 2) := by
  have hsub : Finset.Ioc 0 (n / 2) ⊆ Finset.Ioc 0 n :=
    Finset.Ioc_subset_Ioc_right (Nat.div_le_self n 2)
  have hsdiff : Finset.Ioc 0 n \ Finset.Ioc 0 (n / 2) = Finset.Ioc (n / 2) n := by
    ext m
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have hpsi_diff : psiQuad d n - psiQuad d ((n : ℝ) / 2) =
      ∑ m ∈ Finset.Ioc (n / 2) n, (1 + (kroneckerQuad d m : ℝ)) * Λ m := by
    unfold psiQuad
    rw [Nat.floor_natCast, natFloor_div_two, ← Finset.sum_sdiff_eq_sub hsub, hsdiff]
  have htheta_diff : Chebyshev.theta n - Chebyshev.theta ((n : ℝ) / 2) =
      ∑ p ∈ (Finset.Ioc (n / 2) n).filter Nat.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, natFloor_div_two]
    have hsub' : (Finset.Ioc 0 (n / 2)).filter Nat.Prime ⊆ (Finset.Ioc 0 n).filter Nat.Prime :=
      Finset.filter_subset_filter _ hsub
    rw [← Finset.sum_sdiff_eq_sub hsub']
    congr 1
    ext m
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    by_cases hmp : m.Prime <;> simp [hmp]; omega
  rw [hpsi_diff, htheta_diff, Finset.mul_sum]
  calc
    ∑ p ∈ (Finset.Ioc (n / 2) n).filter Nat.Prime, 2 * Real.log p
      = ∑ p ∈ (Finset.Ioc (n / 2) n).filter Nat.Prime, (1 + (kroneckerQuad d p : ℝ)) * Λ p := by
        apply Finset.sum_congr rfl
        intro p hp_mem
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp_mem
        rcases hp_mem with ⟨⟨hgt, hle⟩, hp⟩
        have hlt : p < n := lt_of_le_of_ne hle (fun heq => hnp (heq ▸ hp))
        have hp2 : p ≠ 2 := by omega
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨hddvd, hsq_d⟩ := hall p hp hgt hlt
        have hd0 : ((d : ℤ) : ZMod p) ≠ 0 := by
          rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
          exact hddvd
        have hleg : @legendreSym p ⟨hp⟩ (d : ℤ) = 1 :=
          (legendreSym.eq_one_iff p hd0).mpr (by simpa using hsq_d)
        have hkron : kroneckerQuad d p = 1 := by
          rw [kroneckerQuad_prime_eq_legendreSym hp hp2, hleg]
        rw [hkron, ArithmeticFunction.vonMangoldt_apply_prime hp]
        norm_num
    _ ≤ ∑ m ∈ Finset.Ioc (n / 2) n, (1 + (kroneckerQuad d m : ℝ)) * Λ m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro m _ _
        have h1 : (0 : ℝ) ≤ 1 + (kroneckerQuad d m : ℝ) := by
          have := kroneckerQuad_ge_neg_one d m
          have : (-1 : ℝ) ≤ (kroneckerQuad d m : ℝ) := by exact_mod_cast this
          linarith
        exact mul_nonneg h1 ArithmeticFunction.vonMangoldt_nonneg

private theorem large_range {x : ℝ} (hx : (1284239 : ℝ)^2 ≤ x) :
    28 ≤ Real.log x ∧ (Real.log x)^2 ≤ Real.sqrt x / 100 := by
  have hx0 : 0 < x := by linarith
  have h28 : Real.exp 28 ≤ x := by
    calc
      Real.exp 28 = Real.exp 1 ^ (28 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72 : ℝ)^28 := by
        have hu : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
        gcongr
      _ ≤ (1284239 : ℝ)^2 := by norm_num
      _ ≤ x := hx
  have hJ : 28 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 28) h28
  refine ⟨hJ, ?_⟩
  have h7 : 280 ≤ Real.exp 7 := by
    calc
      (280 : ℝ) ≤ (5/2 : ℝ)^7 := by norm_num
      _ ≤ Real.exp 1 ^ (7 : ℕ) := by
        have hl : (5/2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        gcongr
      _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
  have h : Real.log x / 28 ≤ Real.exp (Real.log x / 4 - 7) := by
    linarith [Real.add_one_le_exp (Real.log x / 4 - 7)]
  have hj10 : 10 * Real.log x ≤ Real.exp (Real.log x / 4) := by
    calc
      10 * Real.log x = 280 * (Real.log x / 28) := by ring
      _ ≤ Real.exp 7 * Real.exp (Real.log x / 4 - 7) :=
        mul_le_mul h7 h (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hsq : Real.exp (Real.log x / 4)^2 = Real.sqrt x := by
    rw [pow_two, ← Real.exp_add, show Real.log x / 4 + Real.log x / 4 = Real.log x / 2 by ring,
      Real.exp_half, Real.exp_log hx0]
  have ht : (10 * Real.log x)^2 ≤ Real.sqrt x := by
    rw [← hsq]
    gcongr
  linarith

private theorem schBound {x u : ℝ} (hu : 100 ≤ u) (hux : u ≤ x)
    (hS : SchoenfeldPsiBound) :
    |Chebyshev.psi u - u| ≤ Real.sqrt x * (Real.log x)^2 / 24 := by
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hu0 : 0 < u := by linarith
  have hpi : 3 ≤ Real.pi := by linarith [Real.pi_gt_d20]
  refine (hS u (by linarith)).trans ?_
  gcongr; linarith

private theorem quadBound {x u : ℝ} (hu : 100 ≤ u) (hux : u ≤ x)
    (hGM : GrenieMolteniQuadBound)
    {d : ℕ} (hsf : Squarefree d) (hd : 1 < d) (h4 : d % 4 = 1) :
    |psiQuad d u - u| ≤ Real.sqrt x * ((Real.log x / 6 + 2) * Real.log d +
          ((Real.log x)^2 / 24 + 2) * 2) := by
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd.le)
  have hu0 : 0 < u := by linarith
  have hpi : 3 ≤ Real.pi := by linarith [Real.pi_gt_d20]
  refine (hGM d hsf hd h4 u hu).trans ?_
  gcongr <;> linarith

private theorem powersBound {x : ℝ} (hx : 4 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (2 + 2*Real.log x) * Real.sqrt x := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h4le : Real.log 4 ≤ 2 := by linarith [Real.log_two_lt_d9]
  have h4pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hb : x ^ ((1 : ℝ)/3) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine (psi_sub_theta_le_log4_bound hx).trans ?_
  calc
    _ ≤ Real.log 4 * (Real.sqrt x + Real.log x / Real.log 2 * Real.sqrt x) := by gcongr
    _ = (Real.log 4 + 2*Real.log x) * Real.sqrt x := by
      rw [h4]
      field_simp
    _ ≤ _ := by gcongr

/-- An independent squarefree conductor which is square and a unit
on every prime of the upper half interval must be large. -/
theorem log_kernel_bound (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    {n d : ℕ} (hn : 1284239^2 ≤ n) (hnp : ¬n.Prime)
    (hdsf : Squarefree d) (hdgt : 1 < d) (hdmod : d % 4 = 1)
    (hall : ∀ p : ℕ, p.Prime → n / 2 < p → p < n → ¬p ∣ d ∧ IsSquare (d : ZMod p)) :
    Real.sqrt n < Real.log n * Real.log d := by
  set x : ℝ := (n : ℝ)
  have hx : (1284239 : ℝ)^2 ≤ x := by dsimp [x]; exact_mod_cast hn
  obtain ⟨hJ, hJ2⟩ := large_range hx
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hdgt.le)
  have hx0 : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h1 : 2 * (Chebyshev.theta x - Chebyshev.theta (x / 2)) ≤
      psiQuad d x - psiQuad d (x / 2) :=
    split_interval (by omega) hnp hall
  have h2 := powersBound (x := x) (by linarith)
  have h3 := Chebyshev.theta_le_psi (x / 2)
  have hS1 := (abs_le.mp (schBound (x := x) (u := x) (by linarith) le_rfl hS)).1
  have hS2 := (abs_le.mp (schBound (x := x) (u := x/2) (by linarith) (by linarith) hS)).2
  have hK1 := (abs_le.mp (quadBound (x := x) (u := x) (by linarith) le_rfl hGM hdsf hdgt hdmod)).2
  have hK2 := (abs_le.mp (quadBound (x := x) (u := x/2) (by linarith) (by linarith)
    hGM hdsf hdgt hdmod)).1
  have hr : x / 2 ≤ Real.sqrt x *
      ((Real.log x / 3 + 4) * Real.log d + (Real.log x)^2 / 3 + 12 + 4 * Real.log x) := by
    linarith only [h1,h2,h3,hS1,hS2,hK1,hK2]
  have hr' : Real.sqrt x / 2 ≤
      (Real.log x / 3 + 4) * Real.log d + (Real.log x)^2 / 3 + 12 + 4 * Real.log x := by
    apply le_of_mul_le_mul_left _ hsqrt_pos
    rwa [← mul_div_assoc, Real.mul_self_sqrt hx0.le]
  have hm := mul_le_mul_of_nonneg_right
    (show Real.log x / 3 + 4 ≤ 10/21 * Real.log x by linarith only [hJ]) hlogd
  have hpol : (Real.log x)^2 / 3 + 12 + 4 * Real.log x ≤ (Real.log x)^2 := by
    nlinarith only [hJ, sq_nonneg (Real.log x - 28)]
  by_contra! hno
  linarith only [hr',hm,hpol,hno,hJ2,hsqrt_pos]

/-- No nontrivial small conductor can pass all upper-half unit tests. -/
theorem no_small_kernel (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    {n d : ℕ} (hn : 1284239^2 ≤ n) (hnp : ¬n.Prime)
    (hdsf : Squarefree d) (hdgt : 1 < d) (hdmod : d % 4 = 1) (hsmall : d ≤ n^2)
    (hall : ∀ p : ℕ, p.Prime → n / 2 < p → p < n → ¬p ∣ d ∧ IsSquare (d : ZMod p)) :
    False := by
  have h := log_kernel_bound hS hGM hn hnp hdsf hdgt hdmod hall
  have hx : (1284239 : ℝ)^2 ≤ n := by exact_mod_cast hn
  obtain ⟨hJ,hJ2⟩ := large_range hx
  have hn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hlog := Real.log_le_log (show 0 < (d : ℝ) by exact_mod_cast (by omega : 0 < d))
    (show (d : ℝ) ≤ (n : ℝ)^2 by exact_mod_cast hsmall)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ Real.log n by linarith)
  linarith only [h, hm, hJ2, hn0]

end Yamamura.Research.CheapKernel
