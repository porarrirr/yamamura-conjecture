module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-! The arithmetic of the projected cyclotomic budget.
The number-field and asymptotic assemblies are in the strategy note. -/

namespace Yamamura.Research.PolynomialSectorWitness

open Polynomial
open scoped BigOperators

/-- Charge the exact residue order to a primitive cyclotomic value, not to (p^d-1). -/
theorem prime_dvd_primitive_value {q p d : ℕ} [Fact q.Prime]
    [NeZero (d : ZMod q)] (h : IsPrimitiveRoot (p : ZMod q) d) :
    (q : ℤ) ∣ (cyclotomic d ℤ).eval (p : ℤ) := by
  have hroot := isRoot_cyclotomic_iff.mpr h
  rw [← map_cyclotomic_int] at hroot
  rw [IsRoot.def] at hroot
  have hc : (Int.castRingHom (ZMod q)) (p : ℤ) = (p : ZMod q) := by simp
  rw [← hc, eval_map_apply] at hroot
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hroot

noncomputable def oddBudget (sector : ℕ → Prop) [DecidablePred sector] (B : ℕ) : ℤ :=
  ∏ p ∈ (Finset.range (B+1)).filter (fun p => p.Prime ∧ sector p),
    ∏ d ∈ (Finset.Icc 1 (p-2)).filter Odd, (cyclotomic d ℤ).eval (p : ℤ)

/-- One budget product counts only the eligible rational primes and odd degrees. -/
theorem prime_dvd_oddBudget {q p d B : ℕ} [Fact q.Prime]
    (sector : ℕ → Prop) [DecidablePred sector] [NeZero (d : ZMod q)]
    (hp : p.Prime) (hs : sector p) (hpB : p ≤ B)
    (hd : Odd d) (hdp : d ≤ p - 2) (h : IsPrimitiveRoot (p : ZMod q) d) :
    (q : ℤ) ∣ oddBudget sector B := by
  classical
  refine (prime_dvd_primitive_value h).trans ?_
  have hmem : d ∈ (Finset.Icc 1 (p-2)).filter Odd :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd.pos, hdp⟩, hd⟩
  refine (Finset.dvd_prod_of_mem
    (fun f : ℕ => (cyclotomic f ℤ).eval (p : ℤ)) hmem).trans ?_
  unfold oddBudget
  exact Finset.dvd_prod_of_mem
    (fun r : ℕ => ∏ f ∈ (Finset.Icc 1 (r-2)).filter Odd,
      (cyclotomic f ℤ).eval (r : ℤ)) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpB), hp, hs⟩)

/-- A negative projected sign supplies a surviving odd-prime row, if small rows
are absent and the omitted part has even valuation throughout the sector. -/
theorem large_odd_of_sign {ι : Type*} (S : Finset ι) (above : ι → Prop)
    (v w : ι → ℕ) (χ : ι → ℤ)
    (hχ : ∀ i ∈ S, χ i = 1 ∨ χ i = -1)
    (hsmall : ∀ i ∈ S, χ i = -1 → ¬ above i → Even (v i))
    (homit : ∀ i ∈ S, χ i = -1 → Even (w i))
    (hneg : ∏ i ∈ S, χ i ^ v i = -1) :
    ∃ i ∈ S, χ i = -1 ∧ above i ∧ Odd (v i + w i) := by
  classical
  have hx : ∃ i ∈ S, χ i = -1 ∧ Odd (v i) := by
    by_contra! hn
    have h1 : ∏ i ∈ S, χ i ^ v i = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rcases hχ i hi with h | h
      · simp [h]
      · rw [h, neg_one_pow_eq_one_iff_even (by decide)]
        exact hn i hi h
    omega
  obtain ⟨i, hi, hs, hv⟩ := hx
  refine ⟨i, hi, hs, ?_, hv.add_even (homit i hi hs)⟩
  by_contra hn
  exact (Nat.not_even_iff_odd.mpr hv) (hsmall i hi hs hn)

/-- Precisely eight of the sixteen reduced classes modulo 48 have square 25. -/
theorem negative_classes_mod48 :
    ((Finset.range 48).filter (fun i => i.Coprime 48 ∧ i^2 % 48 = 25)).card * 2 =
      ((Finset.range 48).filter (fun i => i.Coprime 48)).card := by decide

/-- The primitive-budget constant leaves strictly more than 15% of the block. -/
theorem budget_margin :
    1 / (3 * Real.pi ^ 2) <
      (35 / 100 : ℝ) * (Real.sqrt (7/4) - Real.sqrt (3/2)) := by
  have hA : (13228/10000 : ℝ) < Real.sqrt (7/4) := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7/4)
    have hn := Real.sqrt_nonneg (7/4 : ℝ)
    by_contra! h
    nlinarith
  have hB : Real.sqrt (3/2) < (12248/10000 : ℝ) := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/2)
    have hn := Real.sqrt_nonneg (3/2 : ℝ)
    by_contra! h
    nlinarith
  have hp : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hp2 : (3.14 : ℝ)^2 < Real.pi^2 := by nlinarith
  have hden : (0 : ℝ) < 3 * Real.pi^2 := by positivity
  apply (div_lt_iff₀ hden).2
  have h₁ : (343/10000 : ℝ) <
      (35 / 100 : ℝ) * (Real.sqrt (7/4) - Real.sqrt (3/2)) := by linarith
  have h₂ : (0 : ℝ) ≤ 343/10000 := by norm_num
  calc
    (1 : ℝ) < (343/10000 : ℝ) * (3 * (3.14 : ℝ)^2) := by norm_num
    _ ≤ (343/10000 : ℝ) * (3 * Real.pi^2) := by gcongr
    _ ≤ _ := by gcongr

/-- Raising the cutoff above every root's cube root still leaves more than 4%. -/
theorem root_budget_margin :
    Real.sqrt (7/4) / (3 * Real.pi ^ 2) <
      (46 / 100 : ℝ) * (Real.sqrt (7/4) - Real.sqrt (3/2)) := by
  have hA : (13228/10000 : ℝ) < Real.sqrt (7/4) := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7/4)
    have hn := Real.sqrt_nonneg (7/4 : ℝ)
    by_contra! h
    nlinarith
  have hAu : Real.sqrt (7/4) < (13229/10000 : ℝ) := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7/4)
    have hn := Real.sqrt_nonneg (7/4 : ℝ)
    by_contra! h
    nlinarith
  have hB : Real.sqrt (3/2) < (12248/10000 : ℝ) := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/2)
    have hn := Real.sqrt_nonneg (3/2 : ℝ)
    by_contra! h
    nlinarith
  have hp : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hp2 : (3.14 : ℝ)^2 < Real.pi^2 := by nlinarith
  have hden : (0 : ℝ) < 3 * Real.pi^2 := by positivity
  apply (div_lt_iff₀ hden).2
  have h₁ : (4508/100000 : ℝ) <
      (46 / 100 : ℝ) * (Real.sqrt (7/4) - Real.sqrt (3/2)) := by linarith
  have h₂ : (0 : ℝ) ≤ 4508/100000 := by norm_num
  calc
    Real.sqrt (7/4) < (13229/10000 : ℝ) := hAu
    _ < (4508/100000 : ℝ) * (3 * (3.14 : ℝ)^2) := by norm_num
    _ ≤ (4508/100000 : ℝ) * (3 * Real.pi^2) := by gcongr
    _ ≤ _ := by gcongr

/-- The period needed by the Band-3 quadratic. -/
theorem bandThree_halfPeriod {K : Type*} [CommRing K] (h7 : (7 : K) = 0)
    (z : K) (hz : z^2 = 2*z-3) : z^24 = -1 := by
  have h4 : z^4 = 3*z-3 := by
    calc
      z^4 = (z^2)^2 := by ring
      _ = 3*z-3 := by rw [hz]; linear_combination 4*hz - z*h7
  have h8 : z^8 = 3 := by
    calc
      z^8 = (z^4)^2 := by ring
      _ = 3 := by rw [h4]; linear_combination 9*hz - 3*h7
  calc
    z^24 = (z^8)^3 := by ring
    _ = -1 := by rw [h8]; linear_combination 4*h7

/-- Exact paired geometric resultant in the negative residue class. -/
theorem bandThree_geometric_pair {K : Type*} [Field K] (h7 : (7 : K) = 0)
    (x y : K) (hs : x+y = 2) (hp : x*y = 3)
    {m : ℕ} (hm : m % 48 = 25) :
    (∑ i ∈ Finset.range m, x^i) * (∑ i ∈ Finset.range m, y^i) = 3 := by
  have pow25 (z : K) (hz : z^2 = 2*z-3) : z^m = -z := by
    have h24 := bandThree_halfPeriod h7 z hz
    have h48 : z^48 = 1 := by
      calc
        z^48 = (z^24)^2 := by ring
        _ = 1 := by rw [h24]; norm_num
    rw [pow_eq_pow_mod m h48, hm]
    calc
      z^25 = z^24*z := by ring
      _ = -z := by rw [h24]; ring
  have hx2 : x^2 = 2*x-3 := by linear_combination x*hs - hp
  have hy2 : y^2 = 2*y-3 := by linear_combination y*hs - hp
  have hx := geom_sum_mul x m
  have hy := geom_sum_mul y m
  rw [pow25 x hx2] at hx
  rw [pow25 y hy2] at hy
  have hn : (-x-1)*(-y-1)=6 := by linear_combination hp+hs
  have hd : (x-1)*(y-1)=2 := by linear_combination hp-hs
  have h₂ : (2 : K) ≠ 0 := by
    intro h
    have he : (1 : K) = 0 := by linear_combination h7 - 3*h
    exact one_ne_zero he
  apply mul_right_cancel₀ h₂
  calc
    _ = ((∑ i ∈ Finset.range m, x^i)*(x-1)) *
      ((∑ i ∈ Finset.range m, y^i)*(y-1)) := by rw [← hd]; ring
    _ = _ := by rw [hx, hy, hn]; ring

/-- The top band-adaptive tail costs less than 20% of the prime-root block. -/
theorem fifth_root_budget_margin :
    ((7/4 : ℝ)^2) / (9 * Real.pi^2 * (3/2) * Real.sqrt (3/2)) <
      (2 / 10 : ℝ) * (Real.sqrt (7/4) - Real.sqrt (3/2)) := by
  have hA : (13228/10000 : ℝ) < Real.sqrt (7/4) := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7/4)
    have hn := Real.sqrt_nonneg (7/4 : ℝ)
    by_contra! h
    nlinarith
  have hB : Real.sqrt (3/2) < (12248/10000 : ℝ) := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/2)
    have hn := Real.sqrt_nonneg (3/2 : ℝ)
    by_contra! h
    nlinarith
  have hBl : (12247/10000 : ℝ) < Real.sqrt (3/2) := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/2)
    have hn := Real.sqrt_nonneg (3/2 : ℝ)
    by_contra! h
    nlinarith
  have hp : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hp2 : (3.14 : ℝ)^2 < Real.pi^2 := by nlinarith
  have hden : (0 : ℝ) < 9 * Real.pi^2 * (3/2) * Real.sqrt (3/2) := by positivity
  apply (div_lt_iff₀ hden).2
  have h₁ : (196/10000 : ℝ) <
      (2 / 10 : ℝ) * (Real.sqrt (7/4) - Real.sqrt (3/2)) := by linarith
  calc
    ((7/4 : ℝ)^2) < (196/10000 : ℝ) *
      (9 * (3.14 : ℝ)^2 * (3/2) * (12247/10000)) := by norm_num
    _ ≤ (196/10000 : ℝ) * (9 * Real.pi^2 * (3/2) * Real.sqrt (3/2)) := by gcongr
    _ ≤ _ := by gcongr

end Yamamura.Research.PolynomialSectorWitness
