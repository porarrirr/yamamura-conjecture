module

public import Yamamura.Target
import all Yamamura.Target
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

/-!
# Discriminant–Resultant Identity and Unconditional Nonsquareness Obstructions

This module establishes the exact discriminant–resultant identity for the truncated
logarithmic polynomials `truncatedLog n = 1 + ∑_{k=1}^n X^k / k` and proves
unconditional nonsquareness of `(truncatedLog n).discr` for:

1. All `n ≡ 0 (mod 4)` (including `n = 4` directly and `n ≥ 8` via Bertrand's postulate
   and Band-1 modular resultant reduction);
2. All odd prime powers `n = p ^ e` with `p` an odd prime and `e` odd
   (Cullinan–Gajek-Leonard Theorem 4 / Corollary 1);
3. All `n ≡ 1 (mod 4)` admitting a Band-1 prime `p ∈ (n/2, n)` with `¬ IsSquare (n : ZMod p)`;
4. All `n ≡ 1 (mod 4)` admitting a Band-2 prime `p ≥ 5` with `2 * p < n < 3 * p`,
   `n < p ^ 2`, and `¬ IsSquare ((3 * n * (2 ^ n + 1) : ℕ) : ZMod p)`, proved purely
   algebraically in `(ZMod p)[X]` via the Frobenius identity `(X + 2)^p = X^p + 2`;
5. Concrete odd-square certificates (such as `n = 49` via Band 2 at `p = 19`).
-/

namespace Yamamura.Research

open Polynomial Finset

/-- The geometric sum `G_n(X) = ∑_{k=0}^{n-1} X^k` over any semiring `R`. -/
public noncomputable def geomSum {R : Type*} [Semiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range n, X ^ k

/-- The least common multiple `L_n = lcm(1, 2, ..., n)`. -/
public def lcmRange (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

/-- The integer-scaled truncated logarithm `L_n * F_n(X) ∈ ℤ[X]`. -/
public noncomputable def scaledTruncatedLog (n : ℕ) : ℤ[X] :=
  C (lcmRange n : ℤ) +
    ∑ k ∈ Finset.range n, C ((lcmRange n / (k + 1) : ℕ) : ℤ) * X ^ (k + 1)

/-- The integer critical-value resultant `P_n = Res(L_n F_n, G_n) ∈ ℤ`. -/
public noncomputable def intCriticalProduct (n : ℕ) : ℤ :=
  Polynomial.resultant (scaledTruncatedLog n) (geomSum n) n (n - 1)

/-! ## Basic properties of `geomSum`, `lcmRange`, `truncatedLog`, `scaledTruncatedLog` -/

lemma lcmRange_pos (n : ℕ) : 0 < lcmRange n := by
  unfold lcmRange
  rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro x hx
  simp only [Finset.mem_Icc] at hx
  exact Nat.ne_of_gt hx.1

lemma dvd_lcmRange {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ lcmRange n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

lemma geomSum_coeff {R : Type*} [Semiring R] (n k : ℕ) :
    (geomSum (R := R) n).coeff k = if k < n then 1 else 0 := by
  unfold geomSum
  rw [coeff_finset_sum]
  simp only [coeff_X_pow]
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · simp only [hk, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    have hkb : k ≠ b := by omega
    simp [hkb]

lemma geomSum_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (n : ℕ) :
    (geomSum (R := R) n).map φ = geomSum (R := S) n := by
  unfold geomSum
  simp [Polynomial.map_sum]

lemma geomSum_natDegree {R : Type*} [Semiring R] [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    (geomSum (R := R) n).natDegree = n - 1 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [geomSum_coeff]
    simp [show ¬ k < n by omega]
  · apply le_natDegree_of_ne_zero
    rw [geomSum_coeff]
    simp [show n - 1 < n by omega]

lemma geomSum_mul_X_sub_one {R : Type*} [Ring R] (n : ℕ) :
    geomSum (R := R) n * (X - 1) = X ^ n - 1 := by
  unfold geomSum
  exact geom_sum_mul X n

lemma truncatedLog_coeff (n k : ℕ) :
    (truncatedLog n).coeff k = if k = 0 then 1 else if k ≤ n then (1 : ℚ) / k else 0 := by
  unfold truncatedLog
  rw [coeff_add, coeff_one, coeff_finset_sum]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h0 hkn
  · subst h0
    have : ∑ x ∈ Finset.range n, (if (0 : ℕ) = x + 1 then (1 : ℚ) / (x + 1 : ℕ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp
    rw [this, add_zero]
  · rw [zero_add, Finset.sum_eq_single (k - 1)]
    · have hk1 : k - 1 + 1 = k := by omega
      simp [hk1]
    · intro b _ hbk
      have : k ≠ b + 1 := by omega
      simp [this]
    · intro h
      rw [Finset.mem_range] at h
      omega
  · rw [zero_add]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    have : k ≠ b + 1 := by omega
    simp [this]

lemma truncatedLog_natDegree {n : ℕ} (hn : 0 < n) : (truncatedLog n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [truncatedLog_coeff]
    have h0 : k ≠ 0 := by omega
    have hkn : ¬ k ≤ n := by omega
    simp [h0, hkn]
  · apply le_natDegree_of_ne_zero
    rw [truncatedLog_coeff]
    have h0 : n ≠ 0 := by omega
    simp [h0]

lemma truncatedLog_leadingCoeff {n : ℕ} (hn : 0 < n) :
    (truncatedLog n).leadingCoeff = (1 : ℚ) / n := by
  rw [leadingCoeff, truncatedLog_natDegree hn, truncatedLog_coeff]
  have h0 : n ≠ 0 := by omega
  simp [h0]

lemma truncatedLog_derivative (n : ℕ) :
    Polynomial.derivative (truncatedLog n) = geomSum n := by
  unfold truncatedLog geomSum
  rw [derivative_add, derivative_one, zero_add, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_C_mul_X_pow]
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [show ((1 : ℚ) / (k + 1 : ℕ)) * (k + 1 : ℕ) = 1 by field_simp]
  simp

lemma scaledTruncatedLog_coeff (n k : ℕ) :
    (scaledTruncatedLog n).coeff k =
      if k = 0 then (lcmRange n : ℤ)
      else if k ≤ n then ((lcmRange n / k : ℕ) : ℤ)
      else 0 := by
  unfold scaledTruncatedLog
  rw [coeff_add, coeff_C, coeff_finset_sum]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h0 hkn
  · subst h0
    have : ∑ x ∈ Finset.range n, (if (0 : ℕ) = x + 1 then ((lcmRange n / (x + 1) : ℕ) : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp
    rw [this, add_zero]
  · rw [zero_add, Finset.sum_eq_single (k - 1)]
    · have hk1 : k - 1 + 1 = k := by omega
      simp [hk1]
    · intro b _ hbk
      have : k ≠ b + 1 := by omega
      simp [this]
    · intro h
      rw [Finset.mem_range] at h
      omega
  · rw [zero_add]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    have : k ≠ b + 1 := by omega
    simp [this]

lemma scaledTruncatedLog_map_rat (n : ℕ) :
    (scaledTruncatedLog n).map (Int.castRingHom ℚ) = C (lcmRange n : ℚ) * truncatedLog n := by
  ext k
  rw [coeff_map, scaledTruncatedLog_coeff, coeff_C_mul, truncatedLog_coeff]
  split_ifs with h0 hkn
  · simp
  · have hdiv : k ∣ lcmRange n := dvd_lcmRange (by omega) hkn
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    simp only [Int.coe_castRingHom, Int.cast_natCast]
    rw [Nat.cast_div hdiv hk0]
    ring
  · simp

/-! ## Exact Discriminant–Resultant Identity -/

/-- Exact rational relation between `(truncatedLog n).discr` and `intCriticalProduct n`. -/
public theorem discr_truncatedLog_eq {n : ℕ} (hn : 0 < n) :
    (lcmRange n : ℚ) ^ (n - 1) * (truncatedLog n).discr =
      (-1) ^ (n * (n - 1) / 2) * (n : ℚ) * (intCriticalProduct n : ℚ) := by
  have hdeg : 0 < (truncatedLog n).degree := by
    rw [Polynomial.degree_eq_natDegree (by
      intro h
      have := truncatedLog_natDegree hn
      rw [h, natDegree_zero] at this
      omega), truncatedLog_natDegree hn]
    exact_mod_cast hn
  have hres := Polynomial.resultant_deriv hdeg
  rw [truncatedLog_natDegree hn, truncatedLog_derivative, truncatedLog_leadingCoeff hn] at hres
  have hmap : (intCriticalProduct n : ℚ) =
      Polynomial.resultant (C (lcmRange n : ℚ) * truncatedLog n) (geomSum n) n (n - 1) := by
    unfold intCriticalProduct
    have := Polynomial.resultant_map_map (f := scaledTruncatedLog n) (g := geomSum n)
      (m := n) (n := n - 1) (Int.castRingHom ℚ)
    rw [scaledTruncatedLog_map_rat, geomSum_map] at this
    simpa using this.symm
  rw [hmap, Polynomial.resultant_C_mul_left, hres]
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hsign : ((-1 : ℚ) ^ (n * (n - 1) / 2)) * ((-1 : ℚ) ^ (n * (n - 1) / 2)) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (lcmRange n : ℚ) ^ (n - 1) * (truncatedLog n).discr
      = ((-1 : ℚ) ^ (n * (n - 1) / 2) * (-1 : ℚ) ^ (n * (n - 1) / 2)) *
          ((n : ℚ) * ((1 : ℚ) / n)) *
          ((lcmRange n : ℚ) ^ (n - 1) * (truncatedLog n).discr) := by
        rw [hsign]; field_simp
    _ = (-1) ^ (n * (n - 1) / 2) * (n : ℚ) *
          ((lcmRange n : ℚ) ^ (n - 1) *
            ((-1) ^ (n * (n - 1) / 2) * (1 / (n : ℚ)) * (truncatedLog n).discr)) := by
        ring

/-! ## Valuation helpers for `lcmRange` -/

lemma pow_dvd_lcmRange_iff {n p e : ℕ} (hp : p.Prime) (hn : 0 < n) :
    p ^ e ∣ lcmRange n ↔ p ^ e ≤ n := by
  constructor
  · intro hdvd
    by_cases he : e = 0
    · subst he; simp only [pow_zero]; omega
    by_contra hlt
    push Not at hlt
    have aux : ∀ (s : Finset ℕ), (∀ x ∈ s, x ≠ 0) → p ^ e ∣ s.lcm id → ∃ x ∈ s, p ^ e ∣ x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ h
        simp only [Finset.lcm_empty] at h
        have h1 : p ^ e = 1 := Nat.dvd_one.mp h
        have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he
        omega
      | @insert a s has ih =>
        intro hne h
        rw [Finset.lcm_insert] at h
        simp only [id_eq] at h
        have ha0 : a ≠ 0 := hne a (Finset.mem_insert_self a s)
        have hs0 : ∀ x ∈ s, x ≠ 0 := fun x hx => hne x (Finset.mem_insert_of_mem hx)
        have hslcm0 : s.lcm id ≠ 0 := (Finset.lcm_ne_zero_iff).mpr hs0
        have hfac := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hslcm0)).mp h
        rw [Nat.factorization_lcm ha0 hslcm0, Finsupp.sup_apply] at hfac
        rcases le_max_iff.mp hfac with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, (hp.pow_dvd_iff_le_factorization ha0).mpr h1⟩
        · obtain ⟨x, hx, hxd⟩ := ih hs0 ((hp.pow_dvd_iff_le_factorization hslcm0).mpr h2)
          exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩
    obtain ⟨k, hk, hkd⟩ := aux (Finset.Icc 1 n) (fun x hx => by rw [Finset.mem_Icc] at hx; omega) hdvd
    rw [Finset.mem_Icc] at hk
    have hle : p ^ e ≤ k := Nat.le_of_dvd (by omega) hkd
    omega
  · intro hle
    exact dvd_lcmRange (Nat.one_le_pow e p hp.pos) hle

lemma p_dvd_lcmRange_div {n p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hlt : k.factorization p < (lcmRange n).factorization p) :
    p ∣ lcmRange n / k := by
  have hk0 : k ≠ 0 := by omega
  have hdiv : k ∣ lcmRange n := dvd_lcmRange hk1 hkn
  have hq0 : lcmRange n / k ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hk0, Nat.le_of_dvd (lcmRange_pos n) hdiv⟩
  rw [hp.dvd_iff_one_le_factorization hq0]
  have hmul : k * (lcmRange n / k) = lcmRange n := Nat.mul_div_cancel' hdiv
  have hfac : (lcmRange n).factorization p = k.factorization p + (lcmRange n / k).factorization p := by
    have := congrArg (fun m => m.factorization p) hmul.symm
    rw [Nat.factorization_mul hk0 hq0, Finsupp.add_apply] at this
    exact this
  omega

lemma p_not_dvd_lcmRange_div {n p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (heq : k.factorization p = (lcmRange n).factorization p) :
    ¬ p ∣ lcmRange n / k := by
  have hk0 : k ≠ 0 := by omega
  have hdiv : k ∣ lcmRange n := dvd_lcmRange hk1 hkn
  have hq0 : lcmRange n / k ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hk0, Nat.le_of_dvd (lcmRange_pos n) hdiv⟩
  rw [hp.dvd_iff_one_le_factorization hq0]
  have hmul : k * (lcmRange n / k) = lcmRange n := Nat.mul_div_cancel' hdiv
  have hfac : (lcmRange n).factorization p = k.factorization p + (lcmRange n / k).factorization p := by
    have := congrArg (fun m => m.factorization p) hmul.symm
    rw [Nat.factorization_mul hk0 hq0, Finsupp.add_apply] at this
    exact this
  omega

/-! ## Modular Reduction of `intCriticalProduct` -/

/-- For a prime `p` with `n / 2 < p ≤ n` (Band 1, including `p = n`), `scaledTruncatedLog n`
reduces modulo `p` to `C (L_n / p) * X ^ p`. -/
lemma scaledTruncatedLog_map_zmod_band1 {n p : ℕ} (hp : p.Prime) (hlo : n < 2 * p) (hhi : p ≤ n) :
    (scaledTruncatedLog n).map (Int.castRingHom (ZMod p)) =
      C ((lcmRange n / p : ℕ) : ZMod p) * X ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : 0 < n := lt_of_lt_of_le hp.pos hhi
  have hLfac : (lcmRange n).factorization p = 1 := by
    apply le_antisymm
    · by_contra hge
      push Not at hge
      have h2 : p ^ 2 ∣ lcmRange n :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mpr hge
      have hle : p ^ 2 ≤ n := (pow_dvd_lcmRange_iff hp hn).mp h2
      have : 2 * p ≤ p ^ 2 := by nlinarith [hp.two_le]
      omega
    · have h1 : p ^ 1 ∣ lcmRange n := (pow_dvd_lcmRange_iff hp hn).mpr (by simpa using hhi)
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mp h1
  ext k
  rw [coeff_map, scaledTruncatedLog_coeff, coeff_C_mul_X_pow]
  by_cases h0 : k = 0
  · subst h0
    have hp0 : (0 : ℕ) ≠ p := hp.ne_zero.symm
    simp only [↓reduceIte, hp0, Int.coe_castRingHom, Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff (lcmRange n) p).mpr (dvd_lcmRange hp.one_le hhi)
  · by_cases hkn : k ≤ n
    · by_cases hkp : k = p
      · subst hkp
        simp only [h0, hkn, ↓reduceIte, Int.coe_castRingHom, Int.cast_natCast]
      · simp only [h0, hkn, hkp, ↓reduceIte, Int.coe_castRingHom, Int.cast_natCast]
        apply (ZMod.natCast_eq_zero_iff _ p).mpr
        apply p_dvd_lcmRange_div hp (by omega) hkn
        rw [hLfac]
        have hndvd : ¬ p ∣ k := by
          intro hd
          obtain ⟨m, rfl⟩ := hd
          rcases m with _ | m
          · simp at h0
          · rcases m with _ | m
            · simp at hkp
            · have : 2 * p ≤ p * (m + 1 + 1) := by nlinarith
              omega
        have := mt (hp.dvd_iff_one_le_factorization h0).mpr hndvd
        omega
    · have hkp : k ≠ p := by omega
      simp [h0, hkn, hkp]

/-- Exact Band-1 modular formula for `intCriticalProduct n` modulo `p` (`n / 2 < p ≤ n`). -/
public theorem intCriticalProduct_mod_band1 {n p : ℕ} (hp : p.Prime)
    (hlo : n < 2 * p) (hhi : p ≤ n) :
    (intCriticalProduct n : ZMod p) =
      (-1 : ZMod p) ^ ((n - 1) * (n - p)) * ((lcmRange n / p : ℕ) : ZMod p) ^ (n - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : 0 < n := lt_of_lt_of_le hp.pos hhi
  have hmap := Polynomial.resultant_map_map (f := scaledTruncatedLog n) (g := geomSum n)
    (m := n) (n := n - 1) (Int.castRingHom (ZMod p))
  simp only [Int.coe_castRingHom] at hmap
  unfold intCriticalProduct
  rw [← hmap, scaledTruncatedLog_map_zmod_band1 hp hlo hhi, geomSum_map]
  have hfdeg : (C ((lcmRange n / p : ℕ) : ZMod p) * (X : (ZMod p)[X]) ^ p).natDegree ≤ p := by
    calc (C ((lcmRange n / p : ℕ) : ZMod p) * (X : (ZMod p)[X]) ^ p).natDegree
        ≤ (C ((lcmRange n / p : ℕ) : ZMod p)).natDegree + ((X : (ZMod p)[X]) ^ p).natDegree :=
          natDegree_mul_le
      _ = p := by simp
  have hadd := Polynomial.resultant_add_left_deg
    (C ((lcmRange n / p : ℕ) : ZMod p) * (X : (ZMod p)[X]) ^ p)
    (geomSum (R := ZMod p) n) p (n - 1) (n - p) hfdeg
  rw [show p + (n - p) = n by omega] at hadd
  rw [hadd]
  have hgcoeff : (geomSum (R := ZMod p) n).coeff (n - 1) = 1 := by
    rw [geomSum_coeff]; simp [show n - 1 < n by omega]
  have hgdeg : (geomSum (R := ZMod p) n).natDegree ≤ n - 1 := by
    rw [geomSum_natDegree hn]
  rw [hgcoeff, one_pow, mul_one, Polynomial.resultant_C_mul_left,
    Polynomial.resultant_X_pow_left _ _ _ hgdeg]
  have hg0 : (geomSum (R := ZMod p) n).coeff 0 = 1 := by
    rw [geomSum_coeff]; simp [hn]
  rw [hg0, one_pow, mul_one]

/-- In Band 1 (`n / 2 < p ≤ n`), `p` does not divide `intCriticalProduct n`. -/
public theorem not_dvd_intCriticalProduct_band1 {n p : ℕ} (hp : p.Prime)
    (hlo : n < 2 * p) (hhi : p ≤ n) :
    ¬ ((p : ℤ) ∣ intCriticalProduct n) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : 0 < n := lt_of_lt_of_le hp.pos hhi
  intro hdvd
  have hzero : (intCriticalProduct n : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  rw [intCriticalProduct_mod_band1 hp hlo hhi] at hzero
  have hc : ((lcmRange n / p : ℕ) : ZMod p) ≠ 0 := by
    intro hc0
    have hd : p ∣ lcmRange n / p := (ZMod.natCast_eq_zero_iff _ p).mp hc0
    have hLfac : (lcmRange n).factorization p = 1 := by
      apply le_antisymm
      · by_contra hge
        push Not at hge
        have h2 : p ^ 2 ∣ lcmRange n :=
          (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mpr hge
        have hle : p ^ 2 ≤ n := (pow_dvd_lcmRange_iff hp hn).mp h2
        have : 2 * p ≤ p ^ 2 := by nlinarith [hp.two_le]
        omega
      · have h1 : p ^ 1 ∣ lcmRange n := (pow_dvd_lcmRange_iff hp hn).mpr (by simpa using hhi)
        exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mp h1
    have hpfac : p.factorization p = 1 := by simp [hp.factorization]
    exact p_not_dvd_lcmRange_div hp hp.one_le hhi (by rw [hpfac, hLfac]) hd
  have hsign : (-1 : ZMod p) ^ ((n - 1) * (n - p)) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_ne_zero hsign (pow_ne_zero _ hc) hzero

/-! ## Prime-Power Modular Reduction (Cullinan–Gajek-Leonard Theorem 4) -/

/-- For a prime power `n = p ^ e` (`e ≥ 1`), `scaledTruncatedLog n` reduces modulo `p`
to `C (L_n / n) * X ^ n`. -/
lemma scaledTruncatedLog_map_zmod_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (scaledTruncatedLog (p ^ e)).map (Int.castRingHom (ZMod p)) =
      C ((lcmRange (p ^ e) / p ^ e : ℕ) : ZMod p) * X ^ (p ^ e) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnpos : 0 < p ^ e := Nat.pow_pos hp.pos
  have hLfac : (lcmRange (p ^ e)).factorization p = e := by
    apply le_antisymm
    · by_contra hge
      push Not at hge
      have h1 : p ^ (e + 1) ∣ lcmRange (p ^ e) :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos _))).mpr hge
      have hle : p ^ (e + 1) ≤ p ^ e := (pow_dvd_lcmRange_iff hp hnpos).mp h1
      have : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
      omega
    · have h1 : p ^ e ∣ lcmRange (p ^ e) := (pow_dvd_lcmRange_iff hp hnpos).mpr le_rfl
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos _))).mp h1
  ext k
  rw [coeff_map, scaledTruncatedLog_coeff, coeff_C_mul_X_pow]
  by_cases h0 : k = 0
  · subst h0
    simp only [↓reduceIte, show (0 : ℕ) ≠ p ^ e by omega, Int.coe_castRingHom, Int.cast_natCast]
    have hp1 : p ∣ lcmRange (p ^ e) := by
      have : p ≤ p ^ e := le_self_pow₀ hp.one_le (by omega)
      exact dvd_lcmRange hp.one_le this
    exact (ZMod.natCast_eq_zero_iff _ p).mpr hp1
  · by_cases hkn : k ≤ p ^ e
    · by_cases hkp : k = p ^ e
      · subst hkp
        simp only [h0, hkn, ↓reduceIte, Int.coe_castRingHom, Int.cast_natCast]
      · simp only [h0, hkn, hkp, ↓reduceIte, Int.coe_castRingHom, Int.cast_natCast]
        apply (ZMod.natCast_eq_zero_iff _ p).mpr
        apply p_dvd_lcmRange_div hp (by omega) hkn
        rw [hLfac]
        by_contra hge
        push Not at hge
        have hd : p ^ e ∣ k := (hp.pow_dvd_iff_le_factorization h0).mpr hge
        have hle : p ^ e ≤ k := Nat.le_of_dvd (by omega) hd
        omega
    · have hkp : k ≠ p ^ e := by omega
      simp [h0, hkn, hkp]

/-- Cullinan–Gajek-Leonard Theorem 4: for any prime power `n = p ^ e` (`e ≥ 1`),
`p` does not divide `intCriticalProduct (p ^ e)`. -/
public theorem not_dvd_intCriticalProduct_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ¬ ((p : ℤ) ∣ intCriticalProduct (p ^ e)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : 0 < p ^ e := Nat.pow_pos hp.pos
  have hmod : (intCriticalProduct (p ^ e) : ZMod p) =
      ((lcmRange (p ^ e) / p ^ e : ℕ) : ZMod p) ^ (p ^ e - 1) := by
    have hmap := Polynomial.resultant_map_map (f := scaledTruncatedLog (p ^ e))
      (g := geomSum (p ^ e)) (m := p ^ e) (n := p ^ e - 1) (Int.castRingHom (ZMod p))
    simp only [Int.coe_castRingHom] at hmap
    unfold intCriticalProduct
    rw [← hmap, scaledTruncatedLog_map_zmod_prime_pow hp he, geomSum_map]
    have hgdeg : (geomSum (R := ZMod p) (p ^ e)).natDegree ≤ p ^ e - 1 := by
      rw [geomSum_natDegree hn]
    rw [Polynomial.resultant_C_mul_left, Polynomial.resultant_X_pow_left _ _ _ hgdeg]
    have hg0 : (geomSum (R := ZMod p) (p ^ e)).coeff 0 = 1 := by
      rw [geomSum_coeff]; simp [hn]
    rw [hg0, one_pow, mul_one]
  intro hdvd
  have hzero : (intCriticalProduct (p ^ e) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  rw [hmod] at hzero
  have hc : ((lcmRange (p ^ e) / p ^ e : ℕ) : ZMod p) ≠ 0 := by
    intro hc0
    have hd : p ∣ lcmRange (p ^ e) / p ^ e := (ZMod.natCast_eq_zero_iff _ p).mp hc0
    have hLfac : (lcmRange (p ^ e)).factorization p = e := by
      apply le_antisymm
      · by_contra hge
        push Not at hge
        have h1 : p ^ (e + 1) ∣ lcmRange (p ^ e) :=
          (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos _))).mpr hge
        have hle : p ^ (e + 1) ≤ p ^ e := (pow_dvd_lcmRange_iff hp hn).mp h1
        have : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
        omega
      · have h1 : p ^ e ∣ lcmRange (p ^ e) := (pow_dvd_lcmRange_iff hp hn).mpr le_rfl
        exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos _))).mp h1
    have hpefac : (p ^ e).factorization p = e := by simp [hp.factorization]
    exact p_not_dvd_lcmRange_div hp hn le_rfl (by rw [hpefac, hLfac]) hd
  exact pow_ne_zero _ hc hzero

/-! ## Unconditional Nonsquareness: `n ≡ 0 (mod 4)` and Odd Prime Powers `n = p ^ e` -/

/-- Helper: if `L^(n-1) * q^2 = ± n * P` in `ℚ`, then `v_p(L^(n-1))` and `v_p(n * P)`
must have the same parity for any prime `p` with `P ≠ 0`. -/
lemma even_diff_valuation_of_isSquare_discr {n p : ℕ} (hn : 0 < n)
    (hP0 : intCriticalProduct n ≠ 0) (hsq : IsSquare (truncatedLog n).discr) :
    ((n - 1) * (lcmRange n).factorization p) % 2 =
      (n.factorization p + (intCriticalProduct n).natAbs.factorization p) % 2 := by
  obtain ⟨q, hq⟩ := hsq
  have heq := discr_truncatedLog_eq hn
  rw [hq, ← sq] at heq
  have hb0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hqeq, div_pow] at heq
  have hclear : (lcmRange n : ℚ) ^ (n - 1) * (q.num : ℚ) ^ 2 =
      (-1 : ℚ) ^ (n * (n - 1) / 2) * (n : ℚ) * (intCriticalProduct n : ℚ) * (q.den : ℚ) ^ 2 := by
    field_simp [hb0] at heq ⊢
    linarith
  have hint : (lcmRange n : ℤ) ^ (n - 1) * q.num ^ 2 =
      (-1 : ℤ) ^ (n * (n - 1) / 2) * (n : ℤ) * intCriticalProduct n * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hclear
  have hnat : (lcmRange n) ^ (n - 1) * q.num.natAbs ^ 2 =
      n * (intCriticalProduct n).natAbs * q.den ^ 2 := by
    have := congrArg Int.natAbs hint
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_neg,
      Int.natAbs_one, one_pow, one_mul] at this
    exact this
  have hL0 : lcmRange n ≠ 0 := Nat.ne_of_gt (lcmRange_pos n)
  have hPn0 : (intCriticalProduct n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hP0
  have ha0 : q.num.natAbs ≠ 0 := by
    intro h
    rw [h] at hnat
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hnat
    have hrhs : n * (intCriticalProduct n).natAbs * q.den ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by omega) hPn0) (pow_ne_zero 2 q.den_nz)
    exact hrhs hnat.symm
  have hfac := congrArg (fun m => m.factorization p) hnat
  rw [Nat.factorization_mul (pow_ne_zero _ hL0) (pow_ne_zero _ ha0),
    Nat.factorization_mul (mul_ne_zero (by omega) hPn0) (pow_ne_zero _ q.den_nz),
    Nat.factorization_mul (by omega) hPn0] at hfac
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  omega

/-- Direct proof for `n = 4` using Band 1 at `p = 3`. -/
public theorem not_isSquare_discr_four : ¬ IsSquare (truncatedLog 4).discr := by
  have h3 : (3 : ℕ).Prime := by decide
  have hP : ¬ ((3 : ℤ) ∣ intCriticalProduct 4) :=
    not_dvd_intCriticalProduct_band1 h3 (by decide) (by decide)
  intro hsq
  have hP0 : intCriticalProduct 4 ≠ 0 := fun h => hP (h ▸ dvd_zero _)
  have hpar := even_diff_valuation_of_isSquare_discr (p := 3) (by decide) hP0 hsq
  have hL3 : (lcmRange 4).factorization 3 = 1 := by
    have : lcmRange 4 = 12 := by decide
    rw [this]
    have : (12 : ℕ) = 3 * 4 := by norm_num
    rw [this, Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [h3.factorization]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h43 : (4 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hP3 : (intCriticalProduct 4).natAbs.factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hP (Int.natCast_dvd.mpr hd)
  rw [hL3, h43, hP3] at hpar
  norm_num at hpar

/-- **Theorem (Cullinan–Gajek-Leonard Proposition 1, `n ≡ 0 mod 4`)**:
For every positive multiple `n` of `4`, `(truncatedLog n).discr` is not a rational square. -/
public theorem not_isSquare_discr_of_mod_four_zero {n : ℕ} (hn : 0 < n) (h4 : n % 4 = 0) :
    ¬ IsSquare (truncatedLog n).discr := by
  by_cases hn4 : n = 4
  · subst hn4; exact not_isSquare_discr_four
  have hn8 : 8 ≤ n := by omega
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have h2m : 2 * (n / 2) = n := by omega
  rw [h2m] at hle
  have hlo : n < 2 * p := by omega
  have hlt : p < n := by
    rcases lt_or_eq_of_le hle with h | rfl
    · exact h
    · exfalso
      have h2dvd : 2 ∣ p := by omega
      have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
      omega
  have hP : ¬ ((p : ℤ) ∣ intCriticalProduct n) := not_dvd_intCriticalProduct_band1 hp hlo hle
  have hP0 : intCriticalProduct n ≠ 0 := fun h => hP (h ▸ dvd_zero _)
  intro hsq
  have hpar := even_diff_valuation_of_isSquare_discr (p := p) hn hP0 hsq
  have hLp : (lcmRange n).factorization p = 1 := by
    apply le_antisymm
    · by_contra hge
      push Not at hge
      have h2 : p ^ 2 ∣ lcmRange n :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mpr hge
      have hple : p ^ 2 ≤ n := (pow_dvd_lcmRange_iff hp hn).mp h2
      have : 2 * p ≤ p ^ 2 := by nlinarith [hp.two_le]
      omega
    · have h1 : p ^ 1 ∣ lcmRange n := (pow_dvd_lcmRange_iff hp hn).mpr (by simpa using hle)
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mp h1
  have hnp : n.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    obtain ⟨m, rfl⟩ := hd
    rcases m with _ | m
    · simp at hn
    · rcases m with _ | m
      · simp at hlt
      · have : 2 * p ≤ p * (m + 1 + 1) := by nlinarith
        omega
  have hPp : (intCriticalProduct n).natAbs.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hP (Int.natCast_dvd.mpr hd)
  rw [hLp, hnp, hPp] at hpar
  omega

/-- **Theorem (Cullinan–Gajek-Leonard Corollary 1, odd prime powers)**:
For every odd prime `p` and odd positive integer `e`, `(truncatedLog (p ^ e)).discr`
is not a rational square. -/
public theorem not_isSquare_discr_of_odd_prime_pow {p e : ℕ} (hp : p.Prime)
    (hpodd : p % 2 = 1) (he : e % 2 = 1) :
    ¬ IsSquare (truncatedLog (p ^ e)).discr := by
  have he1 : 1 ≤ e := by omega
  have hn : 0 < p ^ e := Nat.pow_pos hp.pos
  have hP : ¬ ((p : ℤ) ∣ intCriticalProduct (p ^ e)) :=
    not_dvd_intCriticalProduct_prime_pow hp he1
  have hP0 : intCriticalProduct (p ^ e) ≠ 0 := fun h => hP (h ▸ dvd_zero _)
  intro hsq
  have hpar := even_diff_valuation_of_isSquare_discr (p := p) hn hP0 hsq
  have hLfac : (lcmRange (p ^ e)).factorization p = e := by
    apply le_antisymm
    · by_contra hge
      push Not at hge
      have h1 : p ^ (e + 1) ∣ lcmRange (p ^ e) :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos _))).mpr hge
      have hle : p ^ (e + 1) ≤ p ^ e := (pow_dvd_lcmRange_iff hp hn).mp h1
      have : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
      omega
    · have h1 : p ^ e ∣ lcmRange (p ^ e) := (pow_dvd_lcmRange_iff hp hn).mpr le_rfl
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos _))).mp h1
  have hpefac : (p ^ e).factorization p = e := by simp [hp.factorization]
  have hPp : (intCriticalProduct (p ^ e)).natAbs.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hP (Int.natCast_dvd.mpr hd)
  have hpe_odd : p ^ e % 2 = 1 := by
    rw [Nat.pow_mod, hpodd, one_pow]
    norm_num
  rw [hLfac, hpefac, hPp] at hpar
  have heven : (p ^ e - 1) % 2 = 0 := by omega
  have hlhs : ((p ^ e - 1) * e) % 2 = 0 := by
    rw [Nat.mul_mod, heven, zero_mul, Nat.zero_mod]
  omega

/-! ## Local Quadratic-Nonresidue Witnesses for `n ≡ 1 (mod 4)` (Band 1 and Band 2) -/

/-- For `n ≡ 1 (mod 4)`, if `(truncatedLog n).discr` is a rational square, then
`(n : ℤ) * intCriticalProduct n` is an integer square. -/
lemma isSquare_int_of_isSquare_discr_mod_four_one {n : ℕ} (h1 : n % 4 = 1)
    (hsq : IsSquare (truncatedLog n).discr) :
    IsSquare ((n : ℤ) * intCriticalProduct n) := by
  have hn : 0 < n := by omega
  have heq := discr_truncatedLog_eq hn
  have hsign : (-1 : ℚ) ^ (n * (n - 1) / 2) = 1 := by
    have hev : Even (n * (n - 1) / 2) := by
      have h4 : 4 ∣ n - 1 := by omega
      obtain ⟨m, hm⟩ := h4
      refine ⟨n * m, ?_⟩
      rw [hm]
      have : n * (4 * m) = 2 * (2 * (n * m)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      ring
    exact hev.neg_one_pow
  rw [hsign, one_mul] at heq
  obtain ⟨q, hq⟩ := hsq
  have hrat_sq : IsSquare (((n : ℤ) * intCriticalProduct n : ℤ) : ℚ) := by
    refine ⟨(lcmRange n : ℚ) ^ ((n - 1) / 2) * q, ?_⟩
    push_cast
    rw [← heq, hq]
    have h2 : 2 * ((n - 1) / 2) = n - 1 := by omega
    calc
      (lcmRange n : ℚ) ^ (n - 1) * (q * q)
        = (lcmRange n : ℚ) ^ (2 * ((n - 1) / 2)) * (q * q) := by rw [h2]
      _ = ((lcmRange n : ℚ) ^ ((n - 1) / 2) * q) * ((lcmRange n : ℚ) ^ ((n - 1) / 2) * q) := by
          rw [pow_mul']; ring
  obtain ⟨r, hr⟩ := hrat_sq
  have hden : r.den = 1 := by
    have hmul : r.num ^ 2 = ((n : ℤ) * intCriticalProduct n) * (r.den : ℤ) ^ 2 := by
      have hb0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hr' : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      rw [hr', ← sq, div_pow] at hr
      have hcl : (r.num : ℚ) ^ 2 = (((n : ℤ) * intCriticalProduct n : ℤ) : ℚ) * (r.den : ℚ) ^ 2 := by
        field_simp [hb0] at hr ⊢
        linarith
      exact_mod_cast hcl
    have hdvd : (r.den : ℤ) ∣ r.num ^ 2 := ⟨((n : ℤ) * intCriticalProduct n) * r.den, by linarith⟩
    have hcop : IsCoprime (r.den : ℤ) r.num :=
      Int.isCoprime_iff_nat_coprime.mpr r.reduced.symm
    have hcop2 : IsCoprime (r.den : ℤ) (r.num ^ 2) := hcop.pow_right
    have hunit : IsUnit (r.den : ℤ) := isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_left (by simpa using hdvd))
    have := Int.isUnit_iff.mp hunit
    omega
  refine ⟨r.num, ?_⟩
  have hr' : r = (r.num : ℚ) := by
    rw [← Rat.num_div_den r, hden]
    simp
  rw [hr'] at hr
  exact_mod_cast hr

/-- **Theorem (Band-1 quadratic nonresidue criterion for `n ≡ 1 mod 4`)**:
If `n ≡ 1 (mod 4)` and `p` is a prime in `(n / 2, n)` such that `n` is not a square mod `p`,
then `(truncatedLog n).discr` is not a rational square. -/
public theorem not_isSquare_discr_of_band1_nonsquare {n p : ℕ} (hp : p.Prime)
    (h1 : n % 4 = 1) (hlo : n < 2 * p) (hhi : p ≤ n)
    (hnsq : ¬ IsSquare (n : ZMod p)) :
    ¬ IsSquare (truncatedLog n).discr := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : 0 < n := by omega
  intro hsq
  obtain ⟨k, hk⟩ := isSquare_int_of_isSquare_discr_mod_four_one h1 hsq
  have hmod := congrArg (Int.castRingHom (ZMod p)) hk
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast] at hmod
  rw [intCriticalProduct_mod_band1 hp hlo hhi] at hmod
  have heven : Even (n - 1) := ⟨(n - 1) / 2, by omega⟩
  have hsign : (-1 : ZMod p) ^ ((n - 1) * (n - p)) = 1 :=
    (heven.mul_right (n - p)).neg_one_pow
  rw [hsign, one_mul] at hmod
  have hc : ((lcmRange n / p : ℕ) : ZMod p) ≠ 0 := by
    intro hc0
    have hd : p ∣ lcmRange n / p := (ZMod.natCast_eq_zero_iff _ p).mp hc0
    have hLfac : (lcmRange n).factorization p = 1 := by
      apply le_antisymm
      · by_contra hge
        push Not at hge
        have h2 : p ^ 2 ∣ lcmRange n :=
          (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mpr hge
        have hle : p ^ 2 ≤ n := (pow_dvd_lcmRange_iff hp hn).mp h2
        have : 2 * p ≤ p ^ 2 := by nlinarith [hp.two_le]
        omega
      · have h1' : p ^ 1 ∣ lcmRange n := (pow_dvd_lcmRange_iff hp hn).mpr (by simpa using hhi)
        exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mp h1'
    have hpfac : p.factorization p = 1 := by simp [hp.factorization]
    exact p_not_dvd_lcmRange_div hp hp.one_le hhi (by rw [hpfac, hLfac]) hd
  have h2 : 2 * ((n - 1) / 2) = n - 1 := by omega
  set c : ZMod p := ((lcmRange n / p : ℕ) : ZMod p) ^ ((n - 1) / 2)
  have hc0 : c ≠ 0 := pow_ne_zero _ hc
  have hsqc : ((lcmRange n / p : ℕ) : ZMod p) ^ (n - 1) = c ^ 2 := by
    dsimp [c]; rw [← pow_mul, mul_comm, h2]
  rw [hsqc] at hmod
  apply hnsq
  refine ⟨(k : ZMod p) * c⁻¹, ?_⟩
  have : ((k : ZMod p) * c⁻¹) * ((k : ZMod p) * c⁻¹) = (k : ZMod p) * (k : ZMod p) * (c ^ 2)⁻¹ := by
    ring
  rw [this, ← hmod]
  field_simp [hc0]

/-- For a Band-2 prime `p ≥ 5` with `2 * p < n < 3 * p` and `n < p ^ 2`,
`scaledTruncatedLog n` reduces modulo `p` to `C (L_n / (2p)) * (X ^ p * (X + C 2) ^ p)`. -/
lemma scaledTruncatedLog_map_zmod_band2 {n p : ℕ} (hp : p.Prime)
    (hlo : 2 * p < n) (hhi : n < 3 * p) (hsqp : n < p ^ 2) :
    (scaledTruncatedLog n).map (Int.castRingHom (ZMod p)) =
      C ((lcmRange n / (2 * p) : ℕ) : ZMod p) * (X ^ p * (X + C 2) ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : 0 < n := by omega
  have hLfac : (lcmRange n).factorization p = 1 := by
    apply le_antisymm
    · by_contra hge
      push Not at hge
      have h2 : p ^ 2 ∣ lcmRange n :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mpr hge
      have hle : p ^ 2 ≤ n := (pow_dvd_lcmRange_iff hp hn).mp h2
      omega
    · have h1 : p ^ 1 ∣ lcmRange n := (pow_dvd_lcmRange_iff hp hn).mpr (by rw [pow_one]; omega)
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mp h1
  have hfrob : (X + C (2 : ZMod p)) ^ p = X ^ p + C 2 := by
    rw [add_pow_char, ← map_pow, ZMod.pow_card]
  rw [hfrob, mul_add, ← pow_add, show p + p = 2 * p by ring, mul_add]
  have hdiv2 : lcmRange n / p = 2 * (lcmRange n / (2 * p)) := by
    have h2p_dvd : 2 * p ∣ lcmRange n := dvd_lcmRange (by omega) (by omega)
    obtain ⟨m, hm⟩ := h2p_dvd
    rw [hm]
    have hp0 : 0 < p := hp.pos
    have h2p0 : 0 < 2 * p := by omega
    rw [show 2 * p * m = p * (2 * m) by ring, Nat.mul_div_cancel_left _ hp0,
      show p * (2 * m) = (2 * p) * m by ring, Nat.mul_div_cancel_left _ h2p0]
  ext k
  rw [coeff_map, scaledTruncatedLog_coeff, coeff_add, coeff_C_mul_X_pow]
  have hterm2 : (C ((lcmRange n / (2 * p) : ℕ) : ZMod p) * (X ^ p * C 2)).coeff k =
      if k = p then ((lcmRange n / p : ℕ) : ZMod p) else 0 := by
    have hrew : C ((lcmRange n / (2 * p) : ℕ) : ZMod p) * (X ^ p * C 2) =
        C (((lcmRange n / (2 * p) : ℕ) : ZMod p) * 2) * X ^ p := by
      rw [map_mul]; ring
    rw [hrew, coeff_C_mul_X_pow, hdiv2]
    split_ifs <;> simp [mul_comm]
  rw [hterm2]
  by_cases h0 : k = 0
  · subst h0
    have hp0 : p ≠ 0 := hp.ne_zero
    simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_natCast,
      show (0 : ℕ) ≠ 2 * p by omega, show (0 : ℕ) ≠ p by omega, add_zero]
    exact (ZMod.natCast_eq_zero_iff (lcmRange n) p).mpr (dvd_lcmRange hp.one_le (by omega))
  · by_cases hkn : k ≤ n
    · by_cases hk2p : k = 2 * p
      · subst hk2p
        simp only [h0, hkn, ↓reduceIte, show 2 * p ≠ p by omega, Int.coe_castRingHom,
          Int.cast_natCast, add_zero]
      · by_cases hkp : k = p
        · subst hkp
          simp only [h0, hkn, hk2p, ↓reduceIte, Int.coe_castRingHom, Int.cast_natCast, zero_add]
        · simp only [h0, hkn, hk2p, hkp, ↓reduceIte, Int.coe_castRingHom, Int.cast_natCast,
            add_zero]
          apply (ZMod.natCast_eq_zero_iff _ p).mpr
          apply p_dvd_lcmRange_div hp (by omega) hkn
          rw [hLfac]
          have hndvd : ¬ p ∣ k := by
            intro hd
            obtain ⟨m, rfl⟩ := hd
            rcases m with _ | m
            · simp at h0
            · rcases m with _ | m
              · simp at hkp
              · rcases m with _ | m
                · rw [show p * 2 = 2 * p by ring] at hk2p; exact hk2p rfl
                · have : 3 * p ≤ p * (m + 1 + 1 + 1) := by nlinarith
                  omega
          have := mt (hp.dvd_iff_one_le_factorization h0).mpr hndvd
          omega
    · simp [h0, hkn, show k ≠ 2 * p by omega, show k ≠ p by omega]

/-- **Exact Band-2 Frobenius resultant identity**: for odd `n` and prime `p ≥ 5` with
`2 * p < n < 3 * p` and `n < p ^ 2`,
`3 * intCriticalProduct n ≡ (L_n / (2p))^(n-1) * (2^n + 1) (mod p)`. -/
public theorem three_mul_intCriticalProduct_mod_band2 {n p : ℕ} (hp : p.Prime)
    (hodd : n % 2 = 1) (hlo : 2 * p < n) (hhi : n < 3 * p) (hsqp : n < p ^ 2) :
    (3 : ZMod p) * (intCriticalProduct n : ZMod p) =
      ((lcmRange n / (2 * p) : ℕ) : ZMod p) ^ (n - 1) * ((2 : ZMod p) ^ n + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : 0 < n := by omega
  have hmap := Polynomial.resultant_map_map (f := scaledTruncatedLog n) (g := geomSum n)
    (m := n) (n := n - 1) (Int.castRingHom (ZMod p))
  simp only [Int.coe_castRingHom] at hmap
  unfold intCriticalProduct
  rw [← hmap, scaledTruncatedLog_map_zmod_band2 hp hlo hhi hsqp, geomSum_map]
  have hfdeg : (C ((lcmRange n / (2 * p) : ℕ) : ZMod p) *
      ((X : (ZMod p)[X]) ^ p * (X + C 2) ^ p)).natDegree ≤ 2 * p := by
    have hdeg1 : ((X : (ZMod p)[X]) ^ p * (X + C 2) ^ p).natDegree ≤ 2 * p := by
      have hdeg2 : ((X + C (2 : ZMod p)) ^ p).natDegree ≤ p := by
        calc ((X + C (2 : ZMod p)) ^ p).natDegree
            ≤ p * (X + C (2 : ZMod p)).natDegree := natDegree_pow_le
          _ = p := by simp
      calc ((X : (ZMod p)[X]) ^ p * (X + C 2) ^ p).natDegree
          ≤ ((X : (ZMod p)[X]) ^ p).natDegree + ((X + C (2 : ZMod p)) ^ p).natDegree :=
            natDegree_mul_le
        _ ≤ p + p := by rw [natDegree_X_pow]; exact Nat.add_le_add_left hdeg2 p
        _ = 2 * p := by ring
    calc (C ((lcmRange n / (2 * p) : ℕ) : ZMod p) *
          ((X : (ZMod p)[X]) ^ p * (X + C 2) ^ p)).natDegree
        ≤ (C ((lcmRange n / (2 * p) : ℕ) : ZMod p)).natDegree +
            ((X : (ZMod p)[X]) ^ p * (X + C 2) ^ p).natDegree := natDegree_mul_le
      _ ≤ 0 + 2 * p := by rw [natDegree_C]; exact Nat.add_le_add_left hdeg1 0
      _ = 2 * p := zero_add _
  have hadd := Polynomial.resultant_add_left_deg
    (C ((lcmRange n / (2 * p) : ℕ) : ZMod p) * ((X : (ZMod p)[X]) ^ p * (X + C 2) ^ p))
    (geomSum (R := ZMod p) n) (2 * p) (n - 1) (n - 2 * p) hfdeg
  rw [show 2 * p + (n - 2 * p) = n by omega] at hadd
  rw [hadd]
  have heven : Even (n - 1) := ⟨(n - 1) / 2, by omega⟩
  have hsign : (-1 : ZMod p) ^ ((n - 1) * (n - 2 * p)) = 1 :=
    (heven.mul_right _).neg_one_pow
  have hgcoeff : (geomSum (R := ZMod p) n).coeff (n - 1) = 1 := by
    rw [geomSum_coeff]; simp [show n - 1 < n by omega]
  have hgdeg : (geomSum (R := ZMod p) n).natDegree ≤ n - 1 := by
    rw [geomSum_natDegree hn]
  rw [hsign, hgcoeff, one_pow, mul_one, one_mul, Polynomial.resultant_C_mul_left]
  have h2p : 2 * p = p + p := by ring
  have hxp_deg : (X ^ p : (ZMod p)[X]).natDegree = p := natDegree_X_pow p
  have hx2p_deg : ((X + C (2 : ZMod p)) ^ p).natDegree = p := by
    rw [natDegree_pow' (by simp [leadingCoeff_X_add_C]), natDegree_X_add_C, mul_one]
  have hmul : Polynomial.resultant ((X : (ZMod p)[X]) ^ p * (X + C 2) ^ p)
        (geomSum (R := ZMod p) n) (2 * p) (n - 1) =
      Polynomial.resultant ((X : (ZMod p)[X]) ^ p) (geomSum (R := ZMod p) n) p (n - 1) *
      Polynomial.resultant ((X + C (2 : ZMod p)) ^ p) (geomSum (R := ZMod p) n) p (n - 1) := by
    have hml := Polynomial.resultant_mul_left ((X : (ZMod p)[X]) ^ p) ((X + C (2 : ZMod p)) ^ p)
      (geomSum (R := ZMod p) n) (n - 1) hgdeg
    rw [hxp_deg, hx2p_deg, ← h2p] at hml
    exact hml
  rw [hmul, Polynomial.resultant_X_pow_left _ _ _ hgdeg]
  have hg0 : (geomSum (R := ZMod p) n).coeff 0 = 1 := by
    rw [geomSum_coeff]; simp [hn]
  rw [hg0, one_pow, one_mul]
  have hres2 : Polynomial.resultant ((X + C (2 : ZMod p)) ^ p) (geomSum (R := ZMod p) n) p (n - 1) =
      (Polynomial.eval (-2 : ZMod p) (geomSum (R := ZMod p) n)) ^ p := by
    have h1 := Polynomial.resultant_pow_left (f := X + C (2 : ZMod p))
      (g := geomSum (R := ZMod p) n) (m := p) (n := n - 1)
      (by simp [leadingCoeff_X_add_C]) hgdeg
    rw [hx2p_deg, natDegree_X_add_C, Polynomial.resultant_X_add_C_left _ _ _ hgdeg] at h1
    exact h1
  rw [hres2, ZMod.pow_card]
  have heval : (3 : ZMod p) * Polynomial.eval (-2 : ZMod p) (geomSum (R := ZMod p) n) =
      (2 : ZMod p) ^ n + 1 := by
    have hgeom := congrArg (Polynomial.eval (-2 : ZMod p)) (geomSum_mul_X_sub_one (R := ZMod p) n)
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow] at hgeom
    have hneg : (-2 : ZMod p) ^ n = -((2 : ZMod p) ^ n) := by
      have : Odd n := Nat.odd_iff.mpr hodd
      rw [neg_eq_neg_one_mul, mul_pow, this.neg_one_pow, neg_one_mul]
    rw [hneg] at hgeom
    linear_combination -hgeom
  calc
    (3 : ZMod p) * (((lcmRange n / (2 * p) : ℕ) : ZMod p) ^ (n - 1) *
        Polynomial.eval (-2 : ZMod p) (geomSum (R := ZMod p) n))
      = ((lcmRange n / (2 * p) : ℕ) : ZMod p) ^ (n - 1) *
          ((3 : ZMod p) * Polynomial.eval (-2 : ZMod p) (geomSum (R := ZMod p) n)) := by ring
    _ = ((lcmRange n / (2 * p) : ℕ) : ZMod p) ^ (n - 1) * ((2 : ZMod p) ^ n + 1) := by rw [heval]

/-- **Theorem (Band-2 quadratic nonresidue criterion for `n ≡ 1 mod 4`)**:
If `n ≡ 1 (mod 4)` and `p ≥ 5` is a prime with `2 * p < n < 3 * p` and `n < p ^ 2` such that
`3 * n * (2 ^ n + 1)` is not a square in `ZMod p`, then `(truncatedLog n).discr` is not a square. -/
public theorem not_isSquare_discr_of_band2_nonsquare {n p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (h1 : n % 4 = 1) (hlo : 2 * p < n) (hhi : n < 3 * p) (hsqp : n < p ^ 2)
    (hnsq : ¬ IsSquare ((3 * n * (2 ^ n + 1) : ℕ) : ZMod p)) :
    ¬ IsSquare (truncatedLog n).discr := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : 0 < n := by omega
  intro hsq
  obtain ⟨k, hk⟩ := isSquare_int_of_isSquare_discr_mod_four_one h1 hsq
  have hmod := congrArg (Int.castRingHom (ZMod p)) hk
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast] at hmod
  have hodd : n % 2 = 1 := by omega
  have h3 := three_mul_intCriticalProduct_mod_band2 hp hodd hlo hhi hsqp
  have hc : ((lcmRange n / (2 * p) : ℕ) : ZMod p) ≠ 0 := by
    intro hc0
    have hd : p ∣ lcmRange n / (2 * p) := (ZMod.natCast_eq_zero_iff _ p).mp hc0
    have hLfac : (lcmRange n).factorization p = 1 := by
      apply le_antisymm
      · by_contra hge
        push Not at hge
        have h2 : p ^ 2 ∣ lcmRange n :=
          (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mpr hge
        have hle : p ^ 2 ≤ n := (pow_dvd_lcmRange_iff hp hn).mp h2
        omega
      · have h1' : p ^ 1 ∣ lcmRange n := (pow_dvd_lcmRange_iff hp hn).mpr (by rw [pow_one]; omega)
        exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmRange_pos n))).mp h1'
    have h2pfac : (2 * p).factorization p = 1 := by
      rw [Nat.factorization_mul (by norm_num) hp.ne_zero, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by
          intro hd2; have := Nat.le_of_dvd (by norm_num) hd2; omega)]
      simp [hp.factorization]
    exact p_not_dvd_lcmRange_div hp (by omega) (by omega) (by rw [h2pfac, hLfac]) hd
  have h2 : 2 * ((n - 1) / 2) = n - 1 := by omega
  set c : ZMod p := ((lcmRange n / (2 * p) : ℕ) : ZMod p) ^ ((n - 1) / 2)
  have hc0 : c ≠ 0 := pow_ne_zero _ hc
  have hsqc : ((lcmRange n / (2 * p) : ℕ) : ZMod p) ^ (n - 1) = c ^ 2 := by
    dsimp [c]; rw [← pow_mul, mul_comm ((n - 1) / 2) 2, h2]
  rw [hsqc] at h3
  apply hnsq
  refine ⟨(3 : ZMod p) * (k : ZMod p) * c⁻¹, ?_⟩
  have hmul : ((3 : ZMod p) * (k : ZMod p) * c⁻¹) * ((3 : ZMod p) * (k : ZMod p) * c⁻¹) =
      (9 : ZMod p) * ((k : ZMod p) * (k : ZMod p)) * (c ^ 2)⁻¹ := by ring
  rw [hmul, ← hmod]
  push_cast
  have h3' : (3 : ZMod p) * (n : ZMod p) * ((2 : ZMod p) ^ n + 1) * c ^ 2 =
      (9 : ZMod p) * ((n : ZMod p) * (intCriticalProduct n : ZMod p)) := by
    linear_combination -3 * (n : ZMod p) * h3
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  rw [← h3']
  field_simp [hc2]

/-! ## Concrete Odd-Square Certificates -/

/-- `n = 49` (hard dyadic quarter odd square) has nonsquare discriminant, certified at `p = 19`. -/
public theorem not_isSquare_discr_49 : ¬ IsSquare (truncatedLog 49).discr := by
  refine not_isSquare_discr_of_band2_nonsquare (p := 19) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  decide

/-- `n = 81` (odd square `9^2`) has nonsquare discriminant, certified at `p = 37` (Band 2). -/
public theorem not_isSquare_discr_81 : ¬ IsSquare (truncatedLog 81).discr := by
  refine not_isSquare_discr_of_band2_nonsquare (p := 37) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  decide

end Yamamura.Research
