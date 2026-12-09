module

public import Mathlib.FieldTheory.Separable
public import Yamamura.Research.Basic
import all Yamamura.Target
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separability of `Yamamura.truncatedLog n`

We give a short, elementary proof that `truncatedLog n` is separable over `ℚ` for all `n ≥ 1`.
For `n ≥ 2`, any common root `θ` of `F_n` and `F_n'` satisfies `θ^n = 1` (hence is integral
over `ℤ`). Choosing a Bertrand prime `p ∈ (n/2, n]` and multiplying `F_n(θ) = 0` by
`M = ∏_{1 ≤ k ≤ n, k ≠ p} k` forces `M / p` to be integral over `ℤ`, contradicting `p ∤ M`.
-/

namespace Yamamura.Research

open Polynomial

private lemma isIntegral_rat_iff_exists_int {q : ℚ} (hq : IsIntegral ℤ q) :
    ∃ z : ℤ, (z : ℚ) = q := by
  rcases hq with ⟨P, hP_monic, hP_eval⟩
  set d := P.natDegree
  set a : ℤ := q.num with ha_def
  set b : ℕ := q.den with hb_def
  have hden_ne : (b : ℚ) ≠ 0 := by
    have : 0 < b := hb_def ▸ q.pos
    positivity
  have hq_eq : q = (a : ℚ) / (b : ℚ) := by rw [ha_def, hb_def]; exact (Rat.num_div_den q).symm
  have hsum : (P.coeff d : ℚ) * q ^ d +
      ∑ i ∈ Finset.range d, (P.coeff i : ℚ) * q ^ i = 0 := by
    have hev : Polynomial.eval₂ (Int.castRingHom ℚ) q P = 0 := by
      simpa [Polynomial.aeval_def] using hP_eval
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm] at hev
    simpa [d] using hev
  rw [show P.coeff d = 1 from hP_monic.leadingCoeff, Int.cast_one, one_mul] at hsum
  have hmul := congrArg (fun x => x * ((b : ℚ) ^ d)) hsum
  rw [zero_mul, add_mul, Finset.sum_mul] at hmul
  have hlead : q ^ d * (b : ℚ) ^ d = (a : ℚ) ^ d := by
    rw [hq_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero d hden_ne)]
  have hrest : ∑ i ∈ Finset.range d, (P.coeff i : ℚ) * q ^ i * (b : ℚ) ^ d =
      ∑ i ∈ Finset.range d,
        ((P.coeff i * a ^ i * (b : ℤ) ^ (d - i) : ℤ) : ℚ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hid : i ≤ d := le_of_lt (Finset.mem_range.mp hi)
    rw [hq_eq, div_pow]
    have hpow : (b : ℚ) ^ d = (b : ℚ) ^ i * (b : ℚ) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le hid]
    rw [hpow]
    have hdi : (b : ℚ) ^ i ≠ 0 := pow_ne_zero i hden_ne
    push_cast
    field_simp
  rw [hlead, hrest] at hmul
  have hint_eq : (a ^ d + ∑ i ∈ Finset.range d,
      P.coeff i * a ^ i * (b : ℤ) ^ (d - i) : ℤ) = 0 := by
    exact_mod_cast hmul
  have hden_dvd_sum : (b : ℤ) ∣ ∑ i ∈ Finset.range d,
      P.coeff i * a ^ i * (b : ℤ) ^ (d - i) := by
    apply Finset.dvd_sum
    intro i hi
    have hpos : 1 ≤ d - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hden_dvd_pow : (b : ℤ) ∣ a ^ d := by
    have : a ^ d = -(∑ i ∈ Finset.range d,
        P.coeff i * a ^ i * (b : ℤ) ^ (d - i)) := by linarith
    rw [this]
    exact dvd_neg.mpr hden_dvd_sum
  have hden_dvd_nat : b ∣ a.natAbs ^ d := by
    rw [← Int.natCast_dvd_natCast]
    simpa [Int.natAbs_pow] using Int.dvd_natAbs.mpr hden_dvd_pow
  have hcop : Nat.Coprime b (a.natAbs ^ d) := (hb_def ▸ ha_def ▸ q.reduced.symm).pow_right d
  have hden1 : b = 1 := Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hden_dvd_nat))
  refine ⟨a, ?_⟩
  rw [hq_eq, hden1]
  simp

/-- No field extension of `ℚ` contains a common root of `truncatedLog n` and its derivative. -/
public theorem no_common_root_truncatedLog {K : Type*} [Field K] [Algebra ℚ K]
    {n : ℕ} (hn : 2 ≤ n) (θ : K)
    (hF : aeval θ (truncatedLog n) = 0)
    (hF' : aeval θ (derivative (truncatedLog n)) = 0) : False := by
  -- From `(X - 1) * F_n'(X) = X^n - 1`, we obtain `θ^n = 1`.
  have hθn : θ ^ n = 1 := by
    have hmul := congrArg (aeval θ) (mul_X_sub_one_derivative_truncatedLog n)
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, hF', mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  -- Hence `θ` is integral over `ℤ`.
  have hθ_int : IsIntegral ℤ θ := by
    refine ⟨X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [hθn]
  -- Pick a Bertrand prime `p` with `n / 2 < p ≤ n`.
  obtain ⟨p, hp_prime, hp_gt, hp_le_two⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hp_le : p ≤ n := le_trans hp_le_two (Nat.mul_div_le n 2)
  have hp_pos : 0 < p := hp_prime.pos
  have h2p_gt : n < 2 * p := by omega
  -- Define `M = ∏_{k ∈ (Icc 1 n).erase p} k`, so `p ∤ M`.
  let S : Finset ℕ := (Finset.Icc 1 n).erase p
  let M : ℕ := ∏ k ∈ S, k
  have hprime_dvd_prod : ∀ T : Finset ℕ, p ∣ ∏ k ∈ T, k → ∃ k ∈ T, p ∣ k := by
    intro T
    classical
    refine Finset.induction_on T ?_ ?_
    · intro h
      exact absurd (Nat.dvd_one.mp (by simpa using h)) hp_prime.ne_one
    · intro a s has ih h
      rw [Finset.prod_insert has] at h
      rcases hp_prime.dvd_mul.mp h with hpa | hps
      · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
      · rcases ih hps with ⟨k, hks, hpk⟩
        exact ⟨k, Finset.mem_insert_of_mem hks, hpk⟩
  have hp_not_dvd_M : ¬ p ∣ M := by
    intro hdvd
    rcases hprime_dvd_prod S hdvd with ⟨k, hkS, hpk⟩
    have hkne : k ≠ p := (Finset.mem_erase.mp hkS).1
    have hk_mem : k ∈ Finset.Icc 1 n := (Finset.mem_erase.mp hkS).2
    have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk_mem).2
    rcases hpk with ⟨m, rfl⟩
    rcases m with _ | _ | m
    · omega
    · exact hkne (by ring)
    · nlinarith
  -- Rewrite `aeval θ (truncatedLog n) = 0` as a sum over `Finset.Icc 1 n`.
  have hsum_eq : aeval θ (truncatedLog n) =
      1 + ∑ k ∈ Finset.Icc 1 n, (algebraMap ℚ K ((1 : ℚ) / k)) * θ ^ k := by
    unfold truncatedLog
    simp only [map_add, map_one, map_sum, map_mul, aeval_C, aeval_X_pow]
    congr 1
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k - 1, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · omega
    · intro i _
      rfl
  rw [hsum_eq] at hF
  -- Multiply by `(M : K)` and isolate the `k = p` term.
  have hp_mem : p ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hp_pos, hp_le⟩
  have hsplit : (M : K) * (1 + ∑ k ∈ Finset.Icc 1 n, (algebraMap ℚ K ((1 : ℚ) / k)) * θ ^ k) =
      (M : K) + (algebraMap ℚ K ((M : ℚ) / p)) * θ ^ p +
        ∑ k ∈ S, ((M / k : ℕ) : K) * θ ^ k := by
    rw [mul_add, mul_one, Finset.mul_sum, ← Finset.add_sum_erase _ _ hp_mem]
    have hp_term : (M : K) * ((algebraMap ℚ K ((1 : ℚ) / p)) * θ ^ p) =
        (algebraMap ℚ K ((M : ℚ) / p)) * θ ^ p := by
      rw [← mul_assoc]
      congr 1
      have hM : (M : K) = algebraMap ℚ K (M : ℚ) := by simp
      rw [hM, ← map_mul]
      congr 1
      ring
    have hrest : ∑ k ∈ S, (M : K) * ((algebraMap ℚ K ((1 : ℚ) / k)) * θ ^ k) =
        ∑ k ∈ S, ((M / k : ℕ) : K) * θ ^ k := by
      apply Finset.sum_congr rfl
      intro k hkS
      have hkdvd : k ∣ M := Finset.dvd_prod_of_mem _ hkS
      have hk_ne : (k : ℚ) ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hkS).2).1
        positivity
      rw [← mul_assoc]
      congr 1
      have hM : (M : K) = algebraMap ℚ K (M : ℚ) := by simp
      have hMk : ((M / k : ℕ) : K) = algebraMap ℚ K ((M / k : ℕ) : ℚ) := by simp
      rw [hM, hMk, ← map_mul]
      congr 1
      rw [Nat.cast_div hkdvd hk_ne]
      ring
    rw [hp_term, hrest]
    ring
  have hzero : (M : K) + (algebraMap ℚ K ((M : ℚ) / p)) * θ ^ p +
      ∑ k ∈ S, ((M / k : ℕ) : K) * θ ^ k = 0 := by
    rw [← hsplit, hF, mul_zero]
  have hterm : (algebraMap ℚ K ((M : ℚ) / p)) * θ ^ p =
      -((M : K) + ∑ k ∈ S, ((M / k : ℕ) : K) * θ ^ k) := by
    linear_combination hzero
  -- Therefore `(M / p : K) * θ^p` is integral over `ℤ`, hence so is `(M / p : K)`.
  have hprod_int : IsIntegral ℤ ((algebraMap ℚ K ((M : ℚ) / p)) * θ ^ p) := by
    rw [hterm]
    apply IsIntegral.neg
    apply IsIntegral.add
    · exact isIntegral_natCast M
    · apply IsIntegral.sum
      intro k _
      exact IsIntegral.mul (isIntegral_natCast (M / k)) (hθ_int.pow k)
  have hMp_K_int : IsIntegral ℤ (algebraMap ℚ K ((M : ℚ) / p)) := by
    have hmul_int : IsIntegral ℤ (((algebraMap ℚ K ((M : ℚ) / p)) * θ ^ p) * θ ^ (n - p)) :=
      hprod_int.mul (hθ_int.pow (n - p))
    have hpow : θ ^ p * θ ^ (n - p) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hp_le, hθn]
    rwa [mul_assoc, hpow, mul_one] at hmul_int
  have hMp_Q_int : IsIntegral ℤ ((M : ℚ) / p) := by
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := K) (x := (M : ℚ) / p)).mp hMp_K_int
  obtain ⟨z, hz⟩ := isIntegral_rat_iff_exists_int hMp_Q_int
  have hp_ne_Q : (p : ℚ) ≠ 0 := by positivity
  have hzM : (z : ℚ) * p = M := by
    rw [hz]
    field_simp
  have hzM_int : z * (p : ℤ) = (M : ℤ) := by exact_mod_cast hzM
  have hp_dvd_M : p ∣ M := by
    have hd : (p : ℤ) ∣ (M : ℤ) := ⟨z, by linarith⟩
    exact Int.natCast_dvd_natCast.mp hd
  exact hp_not_dvd_M hp_dvd_M

/-- `truncatedLog n` is separable over `ℚ` for every `n ≥ 1`. -/
public theorem separable_truncatedLog {n : ℕ} (hn : 0 < n) : (truncatedLog n).Separable := by
  by_cases h1 : n = 1
  · subst h1
    rw [Polynomial.Separable, derivative_truncatedLog]
    simp [isCoprime_one_right]
  · have hn2 : 2 ≤ n := by omega
    rw [Polynomial.Separable]
    by_contra hnc
    have hne : EuclideanDomain.gcd (truncatedLog n) (derivative (truncatedLog n)) ≠ 0 := by
      intro hg
      exact truncatedLog_ne_zero n (EuclideanDomain.gcd_eq_zero_iff.mp hg).1
    have hnu : ¬ IsUnit (EuclideanDomain.gcd (truncatedLog n) (derivative (truncatedLog n))) := by
      intro hu
      rcases hu with ⟨u, hu⟩
      apply hnc
      refine ⟨↑u⁻¹ * EuclideanDomain.gcdA (truncatedLog n) (derivative (truncatedLog n)),
        ↑u⁻¹ * EuclideanDomain.gcdB (truncatedLog n) (derivative (truncatedLog n)), ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (truncatedLog n) (derivative (truncatedLog n))
      rw [← hu] at hbez
      have hmul := congrArg (fun x => (↑u⁻¹ : ℚ[X]) * x) hbez.symm
      simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using hmul
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
    have hq_F : q ∣ truncatedLog n := dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_left _ _)
    have hq_F' : q ∣ derivative (truncatedLog n) :=
      dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_right _ _)
    have : Fact (Irreducible q) := ⟨hq_irr⟩
    let θ : AdjoinRoot q := AdjoinRoot.root q
    have hq0 : aeval θ q = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hF0 : aeval θ (truncatedLog n) = 0 := by
      rcases hq_F with ⟨r, hr⟩
      rw [hr, map_mul, hq0, zero_mul]
    have hF'0 : aeval θ (derivative (truncatedLog n)) = 0 := by
      rcases hq_F' with ⟨r, hr⟩
      rw [hr, map_mul, hq0, zero_mul]
    exact no_common_root_truncatedLog hn2 θ hF0 hF'0

end Yamamura.Research
