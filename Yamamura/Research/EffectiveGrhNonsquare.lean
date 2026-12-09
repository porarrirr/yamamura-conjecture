module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Yamamura.Research.EffectiveGrhNonsquareFinite
public import Yamamura.Target

/-!
# Effective GRH Reduction for All Nonsquare Degrees

Full Lean 4 formalization of the analytic proof in
`research/strategies/effective-grh-nonsquare-complete.md` (PR #178).

Assuming the explicit GRH bounds of Schoenfeld (1976, Thm. 10) for `ψ(x)` and
Grenié–Molteni (2016, Cor. 1.2, eq. 1.5) for `ψ_{ℚ(√d)}(x)`, we prove
`EffectiveGrhBandOneWitness`: every composite nonsquare `n ≡ 1 [MOD 4]` with
`n ≥ 53667` admits a Band `m = 1` prime witness `p ∈ (n / 2, n)` with
`¬ IsSquare (n : ZMod p)`.

This module is kernel-checked with Lean v4.36.0.
-/

namespace Yamamura.Research.EffectiveGrhNonsquare

open scoped Chebyshev ArithmeticFunction.vonMangoldt

/-! ### 1. Elementary divisibility and squarefree decomposition -/

/-- If `n` is composite and `p` is a prime with `n / 2 < p` and `p < n`, then `p` does not divide `n`. -/
public theorem not_dvd_of_gt_half_lt {n p : ℕ} (_hp : p.Prime) (hgt : n / 2 < p) (hlt : p < n) :
    ¬ (p ∣ n) := by
  rintro ⟨k, rfl⟩
  rcases k with _ | _ | k
  · omega
  · simp at hlt
  · have hp_le_div : p ≤ p * (k + 1 + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      exact Nat.mul_le_mul_left p (by omega : 2 ≤ k + 1 + 1)
    omega

/-- Any odd `n ≡ 1 [MOD 4]` that is not a square has a squarefree part `d > 1` with `d ≡ 1 [MOD 4]`. -/
public theorem exists_squarefree_part_mod_four {n : ℕ} (hmod : n % 4 = 1) (hnsq : ¬ IsSquare n) :
    ∃ d t : ℕ, n = d * t ^ 2 ∧ Squarefree d ∧ 1 < d ∧ d % 4 = 1 ∧ d ≤ n := by
  obtain ⟨t, d, htd, hd⟩ := exists_sq_mul_squarefree n
  have hnpos : 0 < n := by omega
  have hnodd : Odd n := by
    rw [← Nat.not_even_iff_odd, Nat.even_iff]
    omega
  have htodd : Odd t := by
    by_contra htnot
    have hteven : Even t := Nat.not_odd_iff_even.mp htnot
    have hnevenprod : Even (t ^ 2 * d) := by
      have htsq : Even (t ^ 2) := by
        rw [pow_two]
        exact hteven.mul_right t
      exact htsq.mul_right d
    rw [htd] at hnevenprod
    exact (Nat.not_even_iff_odd.mpr hnodd) hnevenprod
  obtain ⟨k, hk⟩ := htodd
  have hdmod : d % 4 = 1 := by
    subst t
    have htsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [htsq] at htd
    have hn_eq : n = d + 4 * (k * (k + 1) * d) := by
      rw [← htd]
      ring
    omega
  have hdpos : 0 < d := by
    by_contra hz
    have hd0 : d = 0 := by omega
    rw [hd0] at htd
    simp at htd
    omega
  have hdgt : 1 < d := by
    by_contra hnot
    have hd1 : d = 1 := by omega
    apply hnsq
    use t
    rw [← htd, hd1]
    simp [pow_two]
  have hdle : d ≤ n := by
    have hdvd : d ∣ n := by
      use t ^ 2
      rw [mul_comm]
      exact htd.symm
    exact Nat.le_of_dvd hnpos hdvd
  exact ⟨d, t, by rw [mul_comm]; exact htd.symm, hd, hdgt, hdmod, hdle⟩

/-! ### 2. Kronecker character and Dedekind Chebyshev function `ψ_{ℚ(√d)}` -/

/-- The Kronecker quadratic character `χ_d(m) = (d / m)` for `d ≡ 1 [MOD 4]`. -/
public def kroneckerQuad (d m : ℕ) : ℤ :=
  if m = 0 then 0
  else
    let a := m.factorization 2
    let b := m / 2 ^ a
    (if d % 8 = 1 then (1 : ℤ) else -1) ^ a * jacobiSym (d : ℤ) b

lemma kroneckerQuad_ge_neg_one (d m : ℕ) : -1 ≤ kroneckerQuad d m := by
  unfold kroneckerQuad
  split_ifs with hm h8
  · omega
  · simp only [one_pow, one_mul]
    rcases jacobiSym.trichotomy (d : ℤ) (m / 2 ^ m.factorization 2) with h | h | h <;> omega
  · have hpow : (-1 : ℤ) ^ m.factorization 2 = 1 ∨ (-1 : ℤ) ^ m.factorization 2 = -1 :=
      neg_one_pow_eq_or ℤ (m.factorization 2)
    rcases hpow with hp | hp <;>
      rcases jacobiSym.trichotomy (d : ℤ) (m / 2 ^ m.factorization 2) with h | h | h <;>
      simp [hp, h]

lemma kroneckerQuad_prime_eq_legendreSym {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    kroneckerQuad d p = @legendreSym p ⟨hp⟩ (d : ℤ) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hfac : p.factorization 2 = 0 := by
    rw [Nat.factorization_eq_zero_of_not_dvd]
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    exact hp2 this.symm
  unfold kroneckerQuad
  simp only [hp0, ↓reduceIte, hfac, pow_zero, Nat.div_one, one_mul]
  exact (@jacobiSym.legendreSym.to_jacobiSym p ⟨hp⟩ (d : ℤ)).symm

/-- The Dedekind Chebyshev function `ψ_K(x)` for `K = ℚ(√d)` (`d > 1` squarefree, `d ≡ 1 [MOD 4]`),
    given via `ζ_K(s) = ζ(s) L(s, χ_d)` by `∑_{0 < m ≤ x} (1 + χ_d(m)) Λ(m)`. -/
public noncomputable def psiQuad (d : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (1 + (kroneckerQuad d m : ℝ)) * Λ m

/-! ### 3. Explicit GRH analytic interfaces -/

/-- Schoenfeld (1976, Thm. 10; Grenié–Molteni 2016, eq. 1.1): explicit RH bound for `ψ(x)`. -/
public def SchoenfeldPsiBound : Prop :=
  ∀ x : ℝ, 73.2 ≤ x →
    |Chebyshev.psi x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)

/-- Grenié–Molteni (2016, Cor. 1.2, eq. 1.5): explicit GRH bound for `ψ_K(x)` on real quadratic
    fields `K = ℚ(√d)` with squarefree `d > 1`, `d ≡ 1 [MOD 4]` (`n_K = 2`, `Δ_K = d`). -/
public def GrenieMolteniQuadBound : Prop :=
  ∀ d : ℕ, Squarefree d → 1 < d → d % 4 = 1 →
    ∀ x : ℝ, 100 ≤ x →
      |psiQuad d x - x| ≤
        Real.sqrt x * ((Real.log x / (2 * Real.pi) + 2) * Real.log d +
          ((Real.log x) ^ 2 / (8 * Real.pi) + 2) * 2)

/-- Analytic GRH interface: for every composite nonsquare `n ≡ 1 [MOD 4]` with `n ≥ 53667`,
    GRH for `ζ_{ℚ(√d)}` yields a prime `p ∈ (n/2, n)` on which `n` is a nonsquare modulo `p`. -/
public def EffectiveGrhBandOneWitness : Prop :=
  ∀ n : ℕ, 53667 ≤ n → n % 4 = 1 → ¬ n.Prime → ¬ IsSquare n →
    ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
      ¬ IsSquare (n : ZMod p)

/-- Finite range `n < 53667` witness statement (verified exhaustively for all 10,577 degrees
    in `Yamamura/Research/check_effective_grh_nonsquare.py`). -/
public def FiniteRangeBandOneWitness : Prop :=
  ∀ n : ℕ, n < 53667 → n % 4 = 1 → ¬ n.Prime → ¬ IsSquare n →
    ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
      ¬ IsSquare (n : ZMod p)

/-! ### 4. Unconditional Chebyshev and Kronecker bounds -/

lemma isSquare_of_mul_sq_zmod {p d t : ℕ} [Fact p.Prime] (ht : ¬ p ∣ t)
    (hsq : IsSquare ((d * t ^ 2 : ℕ) : ZMod p)) : IsSquare (d : ZMod p) := by
  have ht0 : (t : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  rcases hsq with ⟨r, hr⟩
  refine ⟨r * (t : ZMod p)⁻¹, ?_⟩
  have hr' : (d : ZMod p) * (t : ZMod p) ^ 2 = r * r := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hr
  calc
    (d : ZMod p) = (d : ZMod p) * (t : ZMod p) ^ 2 * ((t : ZMod p)⁻¹) ^ 2 := by
      field_simp [ht0]
    _ = r * r * ((t : ZMod p)⁻¹) ^ 2 := by rw [hr']
    _ = r * (t : ZMod p)⁻¹ * (r * (t : ZMod p)⁻¹) := by ring

lemma natFloor_div_two (n : ℕ) : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · have h : (2 * (n / 2) : ℕ) ≤ n := Nat.mul_div_le n 2
    have h' : (2 : ℝ) * (n / 2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith
  · have h : n < 2 * (n / 2) + 2 := by omega
    have h' : (n : ℝ) < 2 * (n / 2 : ℕ) + 2 := by exact_mod_cast h
    linarith

lemma two_mul_theta_sub_le_psiQuad_sub {n d t : ℕ} (hn4 : 4 ≤ n) (hnp : ¬ n.Prime)
    (hndt : n = d * t ^ 2)
    (hall : ∀ p : ℕ, p.Prime → n / 2 < p → p < n → IsSquare (n : ZMod p)) :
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
        have hndvd : ¬ p ∣ n := not_dvd_of_gt_half_lt hp hgt hlt
        have hddvd : ¬ p ∣ d := fun h => hndvd (hndt ▸ dvd_mul_of_dvd_left h _)
        have htdvd : ¬ p ∣ t := fun h => hndvd (hndt ▸ dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
        have : Fact p.Prime := ⟨hp⟩
        have hsq_n : IsSquare (n : ZMod p) := hall p hp hgt hlt
        have hsq_d : IsSquare (d : ZMod p) := isSquare_of_mul_sq_zmod htdvd (hndt ▸ hsq_n)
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

lemma psi_sub_theta_le_log4_bound {x : ℝ} (hx : 4 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      Real.log 4 * (Real.sqrt x + (Real.log x / Real.log 2) * x ^ ((1 : ℝ) / 3)) := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  rw [Chebyshev.psi_eq_theta_add_sum_theta hx2, add_sub_cancel_left]
  set M := ⌊Real.log x / Real.log 2⌋₊
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM2 : 2 ≤ M := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg hx1) hlog2_pos.le)]
    rw [le_div_iff₀ hlog2_pos]
    have : 2 * Real.log 2 = Real.log 4 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      ring
    simp only [Nat.cast_ofNat]
    rw [this]
    exact Real.log_le_log (by norm_num) hx
  have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hterm2 : Chebyshev.theta (x ^ ((1 : ℝ) / (2 : ℕ))) ≤ Real.log 4 * Real.sqrt x := by
    rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
    exact Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x)
  have htail : ∑ k ∈ Finset.Icc 3 M, Chebyshev.theta (x ^ ((1 : ℝ) / k)) ≤
      Real.log 4 * ((Real.log x / Real.log 2) * x ^ ((1 : ℝ) / 3)) := by
    have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc
      ∑ k ∈ Finset.Icc 3 M, Chebyshev.theta (x ^ ((1 : ℝ) / k))
        ≤ ∑ _k ∈ Finset.Icc 3 M, (Real.log 4 * x ^ ((1 : ℝ) / 3)) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          calc
            Chebyshev.theta (x ^ ((1 : ℝ) / k))
              ≤ Real.log 4 * x ^ ((1 : ℝ) / k) :=
                Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 _)
            _ ≤ Real.log 4 * x ^ ((1 : ℝ) / 3) := by
                apply mul_le_mul_of_nonneg_left _ hlog4_nonneg
                exact Real.rpow_le_rpow_of_exponent_le hx1
                  (one_div_le_one_div_of_le (by norm_num) hk3)
      _ = ((Finset.Icc 3 M).card : ℝ) * (Real.log 4 * x ^ ((1 : ℝ) / 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ ((1 : ℝ) / 3)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hlog4_nonneg (Real.rpow_nonneg hx0 _))
          have hcard : (Finset.Icc 3 M).card ≤ M := by
            rw [Nat.card_Icc]
            omega
          calc
            ((Finset.Icc 3 M).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
            _ ≤ Real.log x / Real.log 2 :=
              Nat.floor_le (div_nonneg (Real.log_nonneg hx1) hlog2_pos.le)
      _ = Real.log 4 * ((Real.log x / Real.log 2) * x ^ ((1 : ℝ) / 3)) := by ring
  linarith

/-! ### 5. Explicit error function `E(x)` and monotonicity of `E(x) / √x` -/

/-- The normalized GRH + Chebyshev error function `E(x)` from
    `research/strategies/effective-grh-nonsquare-complete.md`. -/
public noncomputable def E (x : ℝ) : ℝ :=
  (Real.log x / (2 * Real.pi) + 2) * Real.log x + (Real.log x) ^ 2 / (4 * Real.pi) + 4
  + (1 / Real.sqrt 2) *
      ((Real.log (x / 2) / (2 * Real.pi) + 2) * Real.log x
        + (Real.log (x / 2)) ^ 2 / (4 * Real.pi) + 4)
  + (Real.log x) ^ 2 / (4 * Real.pi)
  + (Real.log (x / 2)) ^ 2 / (4 * Real.pi * Real.sqrt 2)
  + 2 * Real.log 4 * (1 + (Real.log x / Real.log 2) / x ^ ((1 : ℝ) / 6))

lemma antitoneOn_log_div_rpow {α : ℝ} (hα : 0 < α) :
    AntitoneOn (fun u : ℝ => Real.log u / u ^ α) (Set.Ici (Real.exp (1 / α))) := by
  have hpos : ∀ u ∈ Set.Ici (Real.exp (1 / α)), 0 < u := fun u hu =>
    lt_of_lt_of_le (Real.exp_pos _) hu
  have hderiv : ∀ u ∈ Set.Ici (Real.exp (1 / α)),
      HasDerivAt (fun t : ℝ => Real.log t / t ^ α)
        ((1 - α * Real.log u) / u ^ (α + 1)) u := by
    intro u hu
    have hu0 : 0 < u := hpos u hu
    have h1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0.ne'
    have h2 : HasDerivAt (fun t : ℝ => t ^ α) (α * u ^ (α - 1)) u := by
      simpa using Real.hasDerivAt_rpow_const (x := u) (p := α) (Or.inl hu0.ne')
    have hq := h1.div h2 (Real.rpow_pos_of_pos hu0 α).ne'
    convert hq using 1
    have hpow1 : u ^ (α + 1) = u ^ α * u := Real.rpow_add_one hu0.ne' α
    have hpow2 : u ^ (α - 1) = u ^ α / u := Real.rpow_sub_one hu0.ne' α
    have hpow_ne : u ^ α ≠ 0 := (Real.rpow_pos_of_pos hu0 α).ne'
    rw [hpow1, hpow2]
    field_simp [hu0.ne', hpow_ne]
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu' : Real.exp (1 / α) ≤ u := interior_subset hu
    have hu0 : 0 < u := hpos u hu'
    rw [(hderiv u hu').deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (Real.rpow_pos_of_pos hu0 _).le
    have hlog : 1 / α ≤ Real.log u := by
      rw [← Real.log_exp (1 / α)]
      exact Real.log_le_log (Real.exp_pos _) hu'
    have hmul : 1 ≤ α * Real.log u := by
      have := mul_le_mul_of_nonneg_left hlog hα.le
      rwa [mul_one_div_cancel hα.ne'] at this
    linarith

lemma exp_four_lt_55 : Real.exp 4 < 55 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h4]
  have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hpow : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := by gcongr
  linarith [show (2.7182818286 : ℝ) ^ 4 < 55 by norm_num]

lemma antitoneOn_E_div_sqrt :
    AntitoneOn (fun x : ℝ => E x / Real.sqrt x) (Set.Ici (53667 : ℝ)) := by
  have h4_le : Real.exp (1 / (1 / 4 : ℝ)) ≤ 26833.5 := by
    have : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
    rw [this]
    linarith [exp_four_lt_55]
  have h2_le : Real.exp (1 / (1 / 2 : ℝ)) ≤ 53667 := by
    have : Real.exp (1 / (1 / 2 : ℝ)) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
    linarith [exp_four_lt_55]
  have h23_le : Real.exp (1 / (2 / 3 : ℝ)) ≤ 53667 := by
    have : Real.exp (1 / (2 / 3 : ℝ)) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
    linarith [exp_four_lt_55]
  have hA14 : AntitoneOn (fun u : ℝ => Real.log u / u ^ ((1 : ℝ) / 4)) (Set.Ici (26833.5 : ℝ)) :=
    (antitoneOn_log_div_rpow (by norm_num : (0 : ℝ) < 1 / 4)).mono (Set.Ici_subset_Ici.mpr h4_le)
  have hA14_x : AntitoneOn (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 4)) (Set.Ici (53667 : ℝ)) :=
    hA14.mono (Set.Ici_subset_Ici.mpr (by norm_num))
  have hA14_x2 : AntitoneOn (fun x : ℝ => Real.log (x / 2) / x ^ ((1 : ℝ) / 4)) (Set.Ici (53667 : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
    have hy0 : 0 < y := by linarith [Set.mem_Ici.mp hy]
    have hx2 : (26833.5 : ℝ) ≤ x / 2 := by linarith [Set.mem_Ici.mp hx]
    have hy2 : (26833.5 : ℝ) ≤ y / 2 := by linarith [Set.mem_Ici.mp hy]
    have hstep := hA14 hx2 hy2 (by linarith)
    have hrx : (x / 2) ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.div_rpow hx0.le (by norm_num) _
    have hry : (y / 2) ^ ((1 : ℝ) / 4) = y ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.div_rpow hy0.le (by norm_num) _
    dsimp only at hstep ⊢
    rw [hrx, hry, div_div_eq_mul_div, div_div_eq_mul_div] at hstep
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
    have hstep' : Real.log (y / 2) / y ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) ≤
        Real.log (x / 2) / x ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) := by
      simpa [mul_div_assoc, mul_comm] using hstep
    exact le_of_mul_le_mul_right hstep' h2pos
  have hA12 : AntitoneOn (fun x : ℝ => Real.log x / Real.sqrt x) (Set.Ici (53667 : ℝ)) := by
    have h := (antitoneOn_log_div_rpow (by norm_num : (0 : ℝ) < 1 / 2)).mono
      (Set.Ici_subset_Ici.mpr h2_le)
    intro x hx y hy hxy
    simpa only [Real.sqrt_eq_rpow] using h hx hy hxy
  have hA23 : AntitoneOn (fun x : ℝ => Real.log x / x ^ ((2 : ℝ) / 3)) (Set.Ici (53667 : ℝ)) :=
    (antitoneOn_log_div_rpow (by norm_num : (0 : ℝ) < 2 / 3)).mono (Set.Ici_subset_Ici.mpr h23_le)
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [Set.mem_Ici.mp hx]
  have hy0 : 0 < y := by linarith [Set.mem_Ici.mp hy]
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hinv_sqrt : 1 / Real.sqrt y ≤ 1 / Real.sqrt x :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hx0) hsqrt_le
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Set.mem_Ici.mp hx])
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith [Set.mem_Ici.mp hy])
  have hlogx2_nn : 0 ≤ Real.log (x / 2) := Real.log_nonneg (by linarith [Set.mem_Ici.mp hx])
  have hlogy2_nn : 0 ≤ Real.log (y / 2) := Real.log_nonneg (by linarith [Set.mem_Ici.mp hy])
  have h14x_le := hA14_x hx hy hxy
  have h14x2_le := hA14_x2 hx hy hxy
  have h12_le := hA12 hx hy hxy
  have h23_le' := hA23 hx hy hxy
  have h14y_nn : 0 ≤ Real.log y / y ^ ((1 : ℝ) / 4) :=
    div_nonneg hlogy_nn (Real.rpow_pos_of_pos hy0 _).le
  have h14y2_nn : 0 ≤ Real.log (y / 2) / y ^ ((1 : ℝ) / 4) :=
    div_nonneg hlogy2_nn (Real.rpow_pos_of_pos hy0 _).le
  have hsq_x : (Real.log y) ^ 2 / Real.sqrt y ≤ (Real.log x) ^ 2 / Real.sqrt x := by
    have hmul := mul_le_mul h14x_le h14x_le h14y_nn (div_nonneg hlogx_nn (Real.rpow_pos_of_pos hx0 _).le)
    have hrx : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = Real.sqrt x := by
      rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
    have hry : y ^ ((1 : ℝ) / 4) * y ^ ((1 : ℝ) / 4) = Real.sqrt y := by
      rw [← Real.rpow_add hy0, Real.sqrt_eq_rpow]; norm_num
    calc
      (Real.log y) ^ 2 / Real.sqrt y
        = (Real.log y / y ^ ((1 : ℝ) / 4)) * (Real.log y / y ^ ((1 : ℝ) / 4)) := by
          rw [div_mul_div_comm, hry, sq]
      _ ≤ (Real.log x / x ^ ((1 : ℝ) / 4)) * (Real.log x / x ^ ((1 : ℝ) / 4)) := hmul
      _ = (Real.log x) ^ 2 / Real.sqrt x := by rw [div_mul_div_comm, hrx, sq]
  have hprod_x : Real.log (y / 2) * Real.log y / Real.sqrt y ≤
      Real.log (x / 2) * Real.log x / Real.sqrt x := by
    have hmul := mul_le_mul h14x2_le h14x_le h14y_nn (div_nonneg hlogx2_nn (Real.rpow_pos_of_pos hx0 _).le)
    have hrx : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = Real.sqrt x := by
      rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
    have hry : y ^ ((1 : ℝ) / 4) * y ^ ((1 : ℝ) / 4) = Real.sqrt y := by
      rw [← Real.rpow_add hy0, Real.sqrt_eq_rpow]; norm_num
    calc
      Real.log (y / 2) * Real.log y / Real.sqrt y
        = (Real.log (y / 2) / y ^ ((1 : ℝ) / 4)) * (Real.log y / y ^ ((1 : ℝ) / 4)) := by
          rw [div_mul_div_comm, hry]
      _ ≤ (Real.log (x / 2) / x ^ ((1 : ℝ) / 4)) * (Real.log x / x ^ ((1 : ℝ) / 4)) := hmul
      _ = Real.log (x / 2) * Real.log x / Real.sqrt x := by rw [div_mul_div_comm, hrx]
  have hsq_x2 : (Real.log (y / 2)) ^ 2 / Real.sqrt y ≤ (Real.log (x / 2)) ^ 2 / Real.sqrt x := by
    have hmul := mul_le_mul h14x2_le h14x2_le h14y2_nn (div_nonneg hlogx2_nn (Real.rpow_pos_of_pos hx0 _).le)
    have hrx : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = Real.sqrt x := by
      rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
    have hry : y ^ ((1 : ℝ) / 4) * y ^ ((1 : ℝ) / 4) = Real.sqrt y := by
      rw [← Real.rpow_add hy0, Real.sqrt_eq_rpow]; norm_num
    calc
      (Real.log (y / 2)) ^ 2 / Real.sqrt y
        = (Real.log (y / 2) / y ^ ((1 : ℝ) / 4)) * (Real.log (y / 2) / y ^ ((1 : ℝ) / 4)) := by
          rw [div_mul_div_comm, hry, sq]
      _ ≤ (Real.log (x / 2) / x ^ ((1 : ℝ) / 4)) * (Real.log (x / 2) / x ^ ((1 : ℝ) / 4)) := hmul
      _ = (Real.log (x / 2)) ^ 2 / Real.sqrt x := by rw [div_mul_div_comm, hrx, sq]
  have hrewrite : ∀ z : ℝ, 0 < z →
      E z / Real.sqrt z =
        (1 / Real.pi) * ((Real.log z) ^ 2 / Real.sqrt z)
        + (2 + 2 / Real.sqrt 2) * (Real.log z / Real.sqrt z)
        + (1 / (2 * Real.pi * Real.sqrt 2)) * (Real.log (z / 2) * Real.log z / Real.sqrt z)
        + (1 / (2 * Real.pi * Real.sqrt 2)) * ((Real.log (z / 2)) ^ 2 / Real.sqrt z)
        + (4 + 4 / Real.sqrt 2 + 2 * Real.log 4) * (1 / Real.sqrt z)
        + (2 * Real.log 4 / Real.log 2) * (Real.log z / z ^ ((2 : ℝ) / 3)) := by
    intro z hz
    have hpow23 : z ^ ((1 : ℝ) / 6) * Real.sqrt z = z ^ ((2 : ℝ) / 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hz]; norm_num
    have hsz : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hz16 : z ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    unfold E
    rw [← hpow23]
    field_simp [hsz, hpi, hs2, hl2, hz16]
    ring
  dsimp only
  rw [hrewrite x hx0, hrewrite y hy0]
  have hc1 : 0 ≤ 1 / Real.pi := by positivity
  have hc2 : 0 ≤ 2 + 2 / Real.sqrt 2 := by positivity
  have hc3 : 0 ≤ 1 / (2 * Real.pi * Real.sqrt 2) := by positivity
  have hc4 : 0 ≤ 4 + 4 / Real.sqrt 2 + 2 * Real.log 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hc5 : 0 ≤ 2 * Real.log 4 / Real.log 2 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  gcongr

/-! ### 6. Rigorous numerical threshold at `N₀ = 53667` -/

lemma log_53667_lt : Real.log 53667 < 16 * Real.log 2 - (1998012 : ℝ) / 10000000 := by
  set v : ℝ := (1998012 : ℝ) / 10000000
  have hexp_v : Real.exp v < 65536 / 53667 := by
    have hb := Real.exp_bound' (x := v) (by norm_num [v]) (by norm_num [v]) (n := 7) (by decide)
    have hnum : (∑ m ∈ Finset.range 7, v ^ m / m.factorial) +
        v ^ 7 * (7 + 1) / ((7 : ℕ).factorial * 7) < 65536 / 53667 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, v]
      norm_num
    exact lt_of_le_of_lt hb hnum
  have h53667_lt : (53667 : ℝ) < Real.exp (16 * Real.log 2 - v) := by
    rw [Real.exp_sub, mul_comm 16, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have h216 : (2 : ℝ) ^ (16 : ℝ) = 65536 := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h216, lt_div_iff₀ (Real.exp_pos v)]
    calc
      53667 * Real.exp v < 53667 * (65536 / 53667) :=
        mul_lt_mul_of_pos_left hexp_v (by norm_num)
      _ = 65536 := by norm_num
  have := Real.log_lt_log (by norm_num : (0 : ℝ) < 53667) h53667_lt
  rwa [Real.log_exp] at this

lemma E_53667_lt_sqrt_div_two : E 53667 < Real.sqrt 53667 / 2 := by
  have hlog2_lo : (6931471803 : ℝ) / 10000000000 < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (6931471808 : ℝ) / 10000000000 := by
    linarith [Real.log_two_lt_d9]
  have hlog4_hi : Real.log 4 < 2 * ((6931471808 : ℝ) / 10000000000) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith
  have hln_hi : Real.log 53667 < 16 * ((6931471808 : ℝ) / 10000000000) - (1998012 : ℝ) / 10000000 := by
    linarith [log_53667_lt]
  have hln2_hi : Real.log (53667 / 2 : ℝ) <
      15 * ((6931471808 : ℝ) / 10000000000) - (1998012 : ℝ) / 10000000 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [log_53667_lt]
  have hpi_lo : (31415926535 : ℝ) / 10000000000 < Real.pi := by
    linarith [Real.pi_gt_d20]
  have hsqrt2_lo : (141421356 : ℝ) / 100000000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrtn_lo : (23166139 : ℝ) / 100000 < Real.sqrt 53667 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hn16_lo : (6141642 : ℝ) / 1000000 < (53667 : ℝ) ^ ((1 : ℝ) / 6) := by
    have hpow : ((6141642 : ℝ) / 1000000) ^ (6 : ℕ) < 53667 := by norm_num
    have hrhs : ((53667 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = 53667 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hle
    push Not at hle
    have : ((53667 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) ≤ ((6141642 : ℝ) / 1000000) ^ (6 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 6
    linarith
  have hln_nn : 0 ≤ Real.log 53667 := Real.log_nonneg (by norm_num)
  have hln2_nn : 0 ≤ Real.log (53667 / 2 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set lnU : ℝ := 16 * ((6931471808 : ℝ) / 10000000000) - (1998012 : ℝ) / 10000000
  set ln2U : ℝ := 15 * ((6931471808 : ℝ) / 10000000000) - (1998012 : ℝ) / 10000000
  set log2L : ℝ := (6931471803 : ℝ) / 10000000000
  set log4U : ℝ := 2 * ((6931471808 : ℝ) / 10000000000)
  set piL : ℝ := (31415926535 : ℝ) / 10000000000
  set sqrt2L : ℝ := (141421356 : ℝ) / 100000000
  set n16L : ℝ := (6141642 : ℝ) / 1000000
  have hE_le : E 53667 ≤
      (lnU / (2 * piL) + 2) * lnU + lnU ^ 2 / (4 * piL) + 4
      + (1 / sqrt2L) * ((ln2U / (2 * piL) + 2) * lnU + ln2U ^ 2 / (4 * piL) + 4)
      + lnU ^ 2 / (4 * piL)
      + ln2U ^ 2 / (4 * piL * sqrt2L)
      + 2 * log4U * (1 + (lnU / log2L) / n16L) := by
    unfold E
    gcongr
  have hnum : (lnU / (2 * piL) + 2) * lnU + lnU ^ 2 / (4 * piL) + 4
      + (1 / sqrt2L) * ((ln2U / (2 * piL) + 2) * lnU + ln2U ^ 2 / (4 * piL) + 4)
      + lnU ^ 2 / (4 * piL)
      + ln2U ^ 2 / (4 * piL * sqrt2L)
      + 2 * log4U * (1 + (lnU / log2L) / n16L) <
      ((23166139 : ℝ) / 100000) / 2 := by
    norm_num [lnU, ln2U, log2L, log4U, piL, sqrt2L, n16L]
  linarith

public theorem E_lt_sqrt_div_two {x : ℝ} (hx : 53667 ≤ x) : E x < Real.sqrt x / 2 := by
  have hx0 : 0 < x := by linarith
  have hmono := antitoneOn_E_div_sqrt (Set.self_mem_Ici) hx hx
  have hbase : E 53667 / Real.sqrt 53667 < 1 / 2 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith [E_53667_lt_sqrt_div_two]
  have hdiv : E x / Real.sqrt x < 1 / 2 := lt_of_le_of_lt hmono hbase
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hx0)] at hdiv
  linarith

/-! ### 7. Main analytic GRH theorem for all composite nonsquare `n ≥ 53667` -/

/-- Formalization of the analytic proof in PR #178: under Schoenfeld's RH bound for `ψ(x)` and
    Grenié–Molteni's GRH bound for `ψ_{ℚ(√d)}(x)`, every composite nonsquare `n ≡ 1 [MOD 4]`
    with `n ≥ 53667` admits a Band `m = 1` prime witness `p ∈ (n/2, n)` with `¬ IsSquare (n : ZMod p)`. -/
public theorem effectiveGrhBandOneWitness_of_bounds
    (hS : SchoenfeldPsiBound)
    (hGM : GrenieMolteniQuadBound) :
    EffectiveGrhBandOneWitness := by
  intro n hn hmod hnp hnsq
  by_contra hno
  push Not at hno
  obtain ⟨d, t, hndt, hdsf, hdgt, hdmod, hdle⟩ := exists_squarefree_part_mod_four hmod hnsq
  set x : ℝ := (n : ℝ)
  have hx53667 : (53667 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hx2_100 : (100 : ℝ) ≤ x / 2 := by linarith
  have hx2_73 : (73.2 : ℝ) ≤ x / 2 := by linarith
  have h1 : 2 * (Chebyshev.theta x - Chebyshev.theta (x / 2)) ≤
      psiQuad d x - psiQuad d (x / 2) :=
    two_mul_theta_sub_le_psiQuad_sub (by omega) hnp hndt hno
  have h2 : Chebyshev.psi x - Chebyshev.theta x ≤
      Real.log 4 * (Real.sqrt x + (Real.log x / Real.log 2) * x ^ ((1 : ℝ) / 3)) :=
    psi_sub_theta_le_log4_bound (by linarith)
  have h3 : Chebyshev.theta (x / 2) ≤ Chebyshev.psi (x / 2) :=
    Chebyshev.theta_le_psi (x / 2)
  have hSn := hS x (by linarith)
  have hSn2 := hS (x / 2) hx2_73
  have hGMn := hGM d hdsf hdgt hdmod x (by linarith)
  have hGMn2 := hGM d hdsf hdgt hdmod (x / 2) hx2_100
  have hlogd_le : Real.log (d : ℝ) ≤ Real.log x := by
    apply Real.log_le_log
    · exact_mod_cast (by omega : 0 < d)
    · dsimp [x]; exact_mod_cast hdle
  have hpsiK_upper : psiQuad d x - psiQuad d (x / 2) ≤
      x / 2 + |psiQuad d x - x| + |psiQuad d (x / 2) - x / 2| := by
    have ha := (abs_le.mp (le_refl |psiQuad d x - x|)).2
    have hb := (abs_le.mp (le_refl |psiQuad d (x / 2) - x / 2|)).1
    linarith
  have hpsi_lower : x / 2 - |Chebyshev.psi x - x| - |Chebyshev.psi (x / 2) - x / 2| ≤
      Chebyshev.psi x - Chebyshev.psi (x / 2) := by
    have ha := (abs_le.mp (le_refl |Chebyshev.psi x - x|)).1
    have hb := (abs_le.mp (le_refl |Chebyshev.psi (x / 2) - x / 2|)).2
    linarith
  have hmain_raw : x / 2 ≤
      |psiQuad d x - x| + |psiQuad d (x / 2) - x / 2|
      + 2 * |Chebyshev.psi x - x| + 2 * |Chebyshev.psi (x / 2) - x / 2|
      + 2 * Real.log 4 * (Real.sqrt x + (Real.log x / Real.log 2) * x ^ ((1 : ℝ) / 3)) := by
    linarith
  have hGMn' : |psiQuad d x - x| ≤
      Real.sqrt x * ((Real.log x / (2 * Real.pi) + 2) * Real.log x +
        (Real.log x) ^ 2 / (4 * Real.pi) + 4) := by
    have hcoeff : 0 ≤ Real.log x / (2 * Real.pi) + 2 := by
      have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      positivity
    calc
      |psiQuad d x - x|
        ≤ Real.sqrt x * ((Real.log x / (2 * Real.pi) + 2) * Real.log (d : ℝ) +
            ((Real.log x) ^ 2 / (8 * Real.pi) + 2) * 2) := hGMn
      _ ≤ Real.sqrt x * ((Real.log x / (2 * Real.pi) + 2) * Real.log x +
            ((Real.log x) ^ 2 / (8 * Real.pi) + 2) * 2) := by gcongr
      _ = Real.sqrt x * ((Real.log x / (2 * Real.pi) + 2) * Real.log x +
            (Real.log x) ^ 2 / (4 * Real.pi) + 4) := by ring
  have hGMn2' : |psiQuad d (x / 2) - x / 2| ≤
      Real.sqrt x * ((1 / Real.sqrt 2) *
        ((Real.log (x / 2) / (2 * Real.pi) + 2) * Real.log x +
          (Real.log (x / 2)) ^ 2 / (4 * Real.pi) + 4)) := by
    have hcoeff : 0 ≤ Real.log (x / 2) / (2 * Real.pi) + 2 := by
      have : 0 ≤ Real.log (x / 2) := Real.log_nonneg (by linarith)
      positivity
    have hsq2 : Real.sqrt (x / 2) = Real.sqrt x * (1 / Real.sqrt 2) := by
      rw [Real.sqrt_div hx0.le, div_eq_mul_one_div]
    calc
      |psiQuad d (x / 2) - x / 2|
        ≤ Real.sqrt (x / 2) * ((Real.log (x / 2) / (2 * Real.pi) + 2) * Real.log (d : ℝ) +
            ((Real.log (x / 2)) ^ 2 / (8 * Real.pi) + 2) * 2) := hGMn2
      _ ≤ Real.sqrt (x / 2) * ((Real.log (x / 2) / (2 * Real.pi) + 2) * Real.log x +
            ((Real.log (x / 2)) ^ 2 / (8 * Real.pi) + 2) * 2) := by gcongr
      _ = Real.sqrt x * ((1 / Real.sqrt 2) *
            ((Real.log (x / 2) / (2 * Real.pi) + 2) * Real.log x +
              (Real.log (x / 2)) ^ 2 / (4 * Real.pi) + 4)) := by
          rw [hsq2]; ring
  have hSn' : 2 * |Chebyshev.psi x - x| ≤ Real.sqrt x * ((Real.log x) ^ 2 / (4 * Real.pi)) := by
    linarith [show 2 * (Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) =
        Real.sqrt x * ((Real.log x) ^ 2 / (4 * Real.pi)) by ring]
  have hSn2' : 2 * |Chebyshev.psi (x / 2) - x / 2| ≤
      Real.sqrt x * ((Real.log (x / 2)) ^ 2 / (4 * Real.pi * Real.sqrt 2)) := by
    have hsq2 : Real.sqrt (x / 2) = Real.sqrt x / Real.sqrt 2 := Real.sqrt_div hx0.le 2
    have heq : 2 * (Real.sqrt (x / 2) * (Real.log (x / 2)) ^ 2 / (8 * Real.pi)) =
        Real.sqrt x * ((Real.log (x / 2)) ^ 2 / (4 * Real.pi * Real.sqrt 2)) := by
      rw [hsq2]; ring
    linarith
  have helem : 2 * Real.log 4 * (Real.sqrt x + (Real.log x / Real.log 2) * x ^ ((1 : ℝ) / 3)) =
      Real.sqrt x * (2 * Real.log 4 * (1 + (Real.log x / Real.log 2) / x ^ ((1 : ℝ) / 6))) := by
    have hpow : x ^ ((1 : ℝ) / 3) = Real.sqrt x / x ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]
      norm_num
    rw [hpow]
    ring
  have hle_sqrtE : x / 2 ≤ Real.sqrt x * E x := by
    have hsum : x / 2 ≤
        Real.sqrt x * ((Real.log x / (2 * Real.pi) + 2) * Real.log x +
          (Real.log x) ^ 2 / (4 * Real.pi) + 4)
        + Real.sqrt x * ((1 / Real.sqrt 2) *
          ((Real.log (x / 2) / (2 * Real.pi) + 2) * Real.log x +
            (Real.log (x / 2)) ^ 2 / (4 * Real.pi) + 4))
        + Real.sqrt x * ((Real.log x) ^ 2 / (4 * Real.pi))
        + Real.sqrt x * ((Real.log (x / 2)) ^ 2 / (4 * Real.pi * Real.sqrt 2))
        + Real.sqrt x * (2 * Real.log 4 * (1 + (Real.log x / Real.log 2) / x ^ ((1 : ℝ) / 6))) := by
      linarith
    calc
      x / 2 ≤ _ := hsum
      _ = Real.sqrt x * E x := by unfold E; ring
  have hlt_sqrt : Real.sqrt x * E x < Real.sqrt x * (Real.sqrt x / 2) :=
    mul_lt_mul_of_pos_left (E_lt_sqrt_div_two hx53667) hsqrt_pos
  have hsq : Real.sqrt x * (Real.sqrt x / 2) = x / 2 := by
    rw [mul_div_assoc', Real.mul_self_sqrt hx0.le]
  linarith

/-- Combining the analytic GRH threshold `N0 = 53667` with the finite range gives a Band `m = 1`
    prime witness for every composite nonsquare `n ≡ 1 [MOD 4]`. -/
public theorem all_composite_nonsquare_band_one_witness
    (hGRH : EffectiveGrhBandOneWitness)
    (hFin : FiniteRangeBandOneWitness) :
    ∀ n : ℕ, n % 4 = 1 → ¬ n.Prime → ¬ IsSquare n →
      ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
        ¬ IsSquare (n : ZMod p) := by
  intro n hmod hnp hnsq
  by_cases h : 53667 ≤ n
  · exact hGRH n h hmod hnp hnsq
  · exact hFin n (Nat.lt_of_not_ge h) hmod hnp hnsq

/-- Unconditional kernel-checked proof of `FiniteRangeBandOneWitness` for all `n < 53667`. -/
public theorem finiteRangeBandOneWitness_proved : FiniteRangeBandOneWitness :=
  fun n hlt hmod _hnp hnsq =>
    EffectiveGrhNonsquareFinite.finite_range_band_one_witness n hlt hmod hnsq

/-- End-to-end conditional Band `m = 1` witness theorem for ALL composite nonsquare
    `n ≡ 1 [MOD 4]`, depending ONLY on the explicit GRH bounds of Schoenfeld (1976) and
    Grenié–Molteni (2016). -/
public theorem all_composite_nonsquare_band_one_witness_of_grh_bounds
    (hS : SchoenfeldPsiBound)
    (hGM : GrenieMolteniQuadBound) :
    ∀ n : ℕ, n % 4 = 1 → ¬ n.Prime → ¬ IsSquare n →
      ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
        ¬ IsSquare (n : ZMod p) :=
  all_composite_nonsquare_band_one_witness
    (effectiveGrhBandOneWitness_of_bounds hS hGM)
    finiteRangeBandOneWitness_proved

end Yamamura.Research.EffectiveGrhNonsquare
