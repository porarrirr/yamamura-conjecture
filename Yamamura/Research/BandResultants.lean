module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Yamamura.Target

/-!
# Exact Band Resultant Identities (m = 1, 2, 3) for Yamamura's Conjecture

This module establishes kernel-verified algebraic identities for the leading-digit
Frobenius resultant bands `m = 1, 2, 3` of the truncated logarithmic polynomials
`F_n(X) = 1 + ∑_{k=1}^n X^k / k` (`Yamamura.truncatedLog n`):

1. Exact global resultant identities over any commutative ring `R`:
   - Band `m = 1`: `Res(G_n, X^k) = (-1)^((n - 1) * k)` (hence `1` for odd `n`).
   - Band `m = 2`: `3 * Res(G_n, X + 2) = 2^n - (-1)^n`.
   - Band `m = 3`: `11 * Res(G_n, 2X^2 + 3X + 6) = 6^n + 2^n - u_n`, where `u_n` is the
     Lucas sequence `u_0 = 2, u_1 = -3, u_{n+2} = -3 u_{n+1} - 12 u_n`.
2. General Frobenius-power resultant formulas over any field `F` for Bands `m = 2, 3`:
   connecting `Res(G_n, H_m(X)^q)` directly to the closed forms above.
3. Certified application to `n = 25, p = 7` (Band `m = 3`), proving that the 7-adic
   resultant unit is `3 ∈ ZMod 7` and `¬ IsSquare (3 : ZMod 7)`, resolving the unique
   odd square `≤ 10^6` that survives both the 2-adic mod-8 band and Band `m = 2`.
-/

namespace Yamamura.Research

open Polynomial Finset

/-- The geometric polynomial `G_n(X) = 1 + X + ... + X^(n-1)` over a commutative ring `R`. -/
public noncomputable def geomPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range n, X ^ k

/-- The Lucas sequence `u_0 = 2`, `u_1 = -3`, `u_{n+2} = -3 u_{n+1} - 12 u_n` governing Band `m = 3`. -/
public def lucas3 : ℕ → ℤ
  | 0 => 2
  | 1 => -3
  | n + 2 => -3 * lucas3 (n + 1) - 12 * lucas3 n

/-- Auxiliary sequences `(a_n, b_n)` satisfying `2^n X^n ≡ a_n X + b_n (mod 2X^2 + 3X + 6)`. -/
def remPair3 : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 =>
    let p := remPair3 n
    (2 * p.2 - 3 * p.1, -6 * p.1)

/-- Quotient polynomial `Q_n` such that `2^n X^n = (2X^2 + 3X + 6) * Q_n + (a_n X + b_n)`. -/
noncomputable def quot3 : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => C 2 * X * quot3 n + C (remPair3 n).1

/-- The Band `m = 3` quadratic factor `2X^2 + 3X + 6` over a commutative ring `R`. -/
public noncomputable def quad3 (R : Type*) [CommRing R] : R[X] :=
  C 2 * X ^ 2 + C 3 * X + C 6

/-! ### Section 1: Basic properties of `geomPoly` -/

public theorem X_sub_one_mul_geomPoly (R : Type*) [CommRing R] (n : ℕ) :
    (X - 1 : R[X]) * geomPoly R n = X ^ n - 1 := by
  unfold geomPoly
  simpa [mul_comm] using geom_sum_mul (X : R[X]) n

theorem geomPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (geomPoly R n).map φ = geomPoly S n := by
  unfold geomPoly
  simp [Polynomial.map_sum]

theorem quad3_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (quad3 R).map φ = quad3 S := by
  unfold quad3
  rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
    map_ofNat φ 2, map_ofNat φ 3, map_ofNat φ 6]

public theorem natDegree_geomPoly (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (geomPoly R n).natDegree = n - 1 := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    unfold geomPoly
    rw [Finset.sum_range_succ]
    rcases m with _ | m'
    · simp
    · have hlt : (∑ k ∈ Finset.range (m' + 1), (X : R[X]) ^ k).natDegree <
          ((X : R[X]) ^ (m' + 1)).natDegree := by
        rw [natDegree_X_pow]
        calc (∑ k ∈ Finset.range (m' + 1), (X : R[X]) ^ k).natDegree
            ≤ Finset.sup (Finset.range (m' + 1)) (fun k => ((X : R[X]) ^ k).natDegree) :=
              natDegree_sum_le _ _
          _ < m' + 1 := by
              rw [Finset.sup_lt_iff (Nat.zero_lt_succ m')]
              intro k hk
              rw [Finset.mem_range] at hk
              rw [natDegree_X_pow]
              exact hk
      rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]

public theorem coeff_zero_geomPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (geomPoly R n).coeff 0 = 1 := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero => simp [geomPoly]
    | succ m ih =>
      unfold geomPoly at ih ⊢
      rw [Finset.sum_range_succ, coeff_add, ih (by omega), coeff_X_pow]
      simp

/-! ### Section 2: Band `m = 1` and Band `m = 2` exact resultant identities -/

/-- Band `m = 1` exact resultant: `Res(G_n, X^k) = (-1)^((n - 1) * k)` for all `n ≥ 1`. -/
public theorem resultant_geomPoly_X_pow (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (geomPoly R n).resultant (X ^ k) (n - 1) k = (-1 : R) ^ ((n - 1) * k) := by
  rw [resultant_X_pow_right _ _ _ (le_of_eq (natDegree_geomPoly R hn))]
  rw [coeff_zero_geomPoly R hn, one_pow, mul_one]

/-- For odd `n`, `Res(G_n, X^k) = 1`. -/
public theorem resultant_geomPoly_X_pow_odd (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : Odd n) (k : ℕ) :
    (geomPoly R n).resultant (X ^ k) (n - 1) k = 1 := by
  rcases hn with ⟨m, rfl⟩
  rw [resultant_geomPoly_X_pow R (by omega : 1 ≤ 2 * m + 1) k]
  have heven : Even ((2 * m + 1 - 1) * k) := ⟨m * k, by simp [two_mul, add_mul]⟩
  exact heven.neg_one_pow

/-- Exact resultant `Res(X^n - 1, X + 2) = 2^n - (-1)^n` over any commutative ring `R`. -/
public theorem resultant_X_pow_sub_one_X_add_two (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    ((X : R[X]) ^ n - 1).resultant (X + C 2) n 1 = (2 : R) ^ n - (-1 : R) ^ n := by
  have h1 : (X + C 2 : R[X]) = (X - C (-2 : R)) ^ 1 := by
    simp [sub_eq_add_neg]
  rw [h1]
  have hdeg : ((X : R[X]) ^ n - 1).natDegree ≤ n := by
    refine le_trans (natDegree_sub_le _ _) ?_
    simp [natDegree_X_pow]
  rw [resultant_X_sub_C_pow_right _ (-2 : R) n 1 hdeg]
  simp only [pow_one, eval_sub, eval_pow, eval_X, eval_one]
  rw [mul_one, mul_sub, mul_one]
  have hpow : (-1 : R) ^ n * (-2 : R) ^ n = (2 : R) ^ n := by
    rw [← mul_pow]
    ring
  rw [hpow]

/-- Band `m = 2` exact resultant identity: `3 * Res(G_n, X + 2) = 2^n - (-1)^n`. -/
public theorem three_mul_resultant_geomPoly_X_add_two (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) :
    (3 : R) * (geomPoly R n).resultant (X + C 2) (n - 1) 1 = (2 : R) ^ n - (-1 : R) ^ n := by
  have hmul := X_sub_one_mul_geomPoly R n
  have hdegX : (X - 1 : R[X]).natDegree = 1 := natDegree_X_sub_C (1 : R)
  have hdegG : (geomPoly R n).natDegree = n - 1 := natDegree_geomPoly R hn
  have hdeg2 : (X + C 2 : R[X]).natDegree ≤ 1 := by
    refine le_trans (natDegree_add_le _ _) ?_
    simp
  have hres := resultant_mul_left (X - 1 : R[X]) (geomPoly R n) (X + C 2 : R[X]) 1 hdeg2
  rw [hmul, hdegX, hdegG, Nat.add_sub_cancel' hn] at hres
  rw [resultant_X_pow_sub_one_X_add_two R n] at hres
  have hlin : (X - 1 : R[X]).resultant (X + C 2) 1 1 = 3 := by
    have hx : (X - 1 : R[X]) = (X - C (1 : R)) ^ 1 := by simp
    rw [hx, resultant_X_sub_C_pow_left (1 : R) (X + C 2) 1 1 hdeg2]
    simp
    norm_num
  rw [hlin] at hres
  exact hres.symm

/-! ### Section 3: Band `m = 3` exact Lucas resultant identity -/

lemma natDegree_quad3_int : (quad3 ℤ).natDegree = 2 := by
  unfold quad3
  compute_degree!

lemma coeff_two_quad3_int : (quad3 ℤ).coeff 2 = 2 := by
  unfold quad3
  simp [coeff_X_pow, coeff_X]

lemma remPair3_div_identity (n : ℕ) :
    C ((2 : ℤ) ^ n) * X ^ n =
      quad3 ℤ * quot3 n + (C (remPair3 n).1 * X + C (remPair3 n).2) := by
  induction n with
  | zero =>
    simp [remPair3, quot3]
  | succ n ih =>
    simp only [pow_succ, quot3, remPair3]
    calc C ((2 : ℤ) ^ n * 2) * X ^ (n + 1)
        = (C 2 * X) * (C ((2 : ℤ) ^ n) * X ^ n) := by rw [map_mul]; ring
      _ = (C 2 * X) * (quad3 ℤ * quot3 n + (C (remPair3 n).1 * X + C (remPair3 n).2)) := by
          rw [ih]
      _ = quad3 ℤ * (C 2 * X * quot3 n + C (remPair3 n).1) +
            (C (2 * (remPair3 n).2 - 3 * (remPair3 n).1) * X + C (-6 * (remPair3 n).1)) := by
          unfold quad3
          simp only [map_sub, map_mul, map_neg, map_ofNat]
          ring

lemma natDegree_quot3_le (n : ℕ) : (quot3 (n + 2)).natDegree ≤ n := by
  induction n with
  | zero =>
    simp [quot3, remPair3]
  | succ n ih =>
    simp only [quot3]
    have h1 : (C (2 : ℤ) * X * quot3 (n + 2)).natDegree ≤ n + 1 := by
      calc (C (2 : ℤ) * X * quot3 (n + 2)).natDegree
          ≤ (C (2 : ℤ) * X).natDegree + (quot3 (n + 2)).natDegree := natDegree_mul_le
        _ ≤ 1 + n := by
            have hcx : (C (2 : ℤ) * X).natDegree ≤ 1 := by
              refine le_trans natDegree_mul_le ?_; simp
            omega
        _ = n + 1 := by omega
    refine le_trans (natDegree_add_le _ _) ?_
    simp only [natDegree_C, max_le_iff]
    exact ⟨h1, Nat.zero_le _⟩

lemma remPair3_norm (n : ℕ) :
    2 * (remPair3 n).2 ^ 2 - 3 * (remPair3 n).1 * (remPair3 n).2 + 6 * (remPair3 n).1 ^ 2 =
      2 * 12 ^ n := by
  induction n with
  | zero => simp [remPair3]
  | succ n ih =>
    simp only [remPair3]
    calc 2 * (-6 * (remPair3 n).1) ^ 2 -
            3 * (2 * (remPair3 n).2 - 3 * (remPair3 n).1) * (-6 * (remPair3 n).1) +
            6 * (2 * (remPair3 n).2 - 3 * (remPair3 n).1) ^ 2
        = 12 * (2 * (remPair3 n).2 ^ 2 - 3 * (remPair3 n).1 * (remPair3 n).2 +
            6 * (remPair3 n).1 ^ 2) := by ring
      _ = 12 * (2 * 12 ^ n) := by rw [ih]
      _ = 2 * 12 ^ (n + 1) := by ring

lemma remPair3_step_lucas (n : ℕ) :
    4 * (remPair3 n).2 - 3 * (remPair3 n).1 = 2 * lucas3 n ∧
    4 * (remPair3 (n + 1)).2 - 3 * (remPair3 (n + 1)).1 = 2 * lucas3 (n + 1) := by
  induction n with
  | zero =>
    simp [remPair3, lucas3]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [lucas3]
    have hrec : 4 * (remPair3 (n + 2)).2 - 3 * (remPair3 (n + 2)).1 =
        -3 * (4 * (remPair3 (n + 1)).2 - 3 * (remPair3 (n + 1)).1) -
        12 * (4 * (remPair3 n).2 - 3 * (remPair3 n).1) := by
      simp only [remPair3]
      ring
    rw [hrec, ih.1, ih.2]
    ring

lemma resultant_quad3_linear (a b : ℤ) :
    (quad3 ℤ).resultant (C a * X + C b) 2 1 = 2 * b ^ 2 - 3 * a * b + 6 * a ^ 2 := by
  unfold resultant sylvester quad3
  rw [Matrix.det_fin_three]
  simp [Matrix.of_apply, Fin.addCases, coeff_X_pow, coeff_X]
  have hb : (b : ℤ[X]).coeff 1 = 0 := by rw [← C_eq_intCast, coeff_C]; simp
  rw [hb]
  ring

/-- Exact integer resultant `Res(2X^2 + 3X + 6, X^n - 1) = 6^n + 2^n - lucas3 n` for `n ≥ 1`. -/
public theorem resultant_quad3_X_pow_sub_one_int {n : ℕ} (hn : 1 ≤ n) :
    (quad3 ℤ).resultant (X ^ n - 1) 2 n = 6 ^ n + 2 ^ n - lucas3 n := by
  rcases n with _ | _ | m
  · omega
  · have h1 : (X ^ 1 - 1 : ℤ[X]) = C 1 * X + C (-1) := by simp [sub_eq_add_neg]
    rw [h1, resultant_quad3_linear]
    simp [lucas3]
  · set n := m + 2 with hn_def
    have hmul : (quad3 ℤ).resultant (C ((2 : ℤ) ^ n) * (X ^ n - 1)) 2 n =
        ((2 : ℤ) ^ n) ^ 2 * (quad3 ℤ).resultant (X ^ n - 1) 2 n :=
      resultant_C_mul_right (quad3 ℤ) (X ^ n - 1) 2 n ((2 : ℤ) ^ n)
    have hrew : C ((2 : ℤ) ^ n) * (X ^ n - 1) =
        (C (remPair3 n).1 * X + C ((remPair3 n).2 - 2 ^ n)) + quad3 ℤ * quot3 n := by
      have hd := remPair3_div_identity n
      rw [mul_sub, mul_one, hd, map_sub]
      ring
    rw [hrew] at hmul
    have hdegQ : (quot3 n).natDegree + 2 ≤ n := by
      rw [hn_def]
      have := natDegree_quot3_le m
      omega
    rw [resultant_add_mul_right (quad3 ℤ) (C (remPair3 n).1 * X + C ((remPair3 n).2 - 2 ^ n))
          (quot3 n) 2 n hdegQ (le_of_eq natDegree_quad3_int)] at hmul
    have hlin_deg : (C (remPair3 n).1 * X + C ((remPair3 n).2 - 2 ^ n) : ℤ[X]).natDegree ≤ 1 := by
      refine le_trans (natDegree_add_le _ _) ?_
      simp only [natDegree_C, max_le_iff, Nat.zero_le, and_true]
      refine le_trans natDegree_mul_le ?_
      simp
    have hdrop : (quad3 ℤ).resultant (C (remPair3 n).1 * X + C ((remPair3 n).2 - 2 ^ n)) 2 n =
        (quad3 ℤ).coeff 2 ^ (n - 1) *
          (quad3 ℤ).resultant (C (remPair3 n).1 * X + C ((remPair3 n).2 - 2 ^ n)) 2 1 := by
      have hadd := resultant_add_right_deg (quad3 ℤ)
        (C (remPair3 n).1 * X + C ((remPair3 n).2 - 2 ^ n)) 2 1 (n - 1) hlin_deg
      have h1 : 1 + (n - 1) = n := by omega
      rw [h1] at hadd
      exact hadd
    rw [hdrop, coeff_two_quad3_int, resultant_quad3_linear] at hmul
    have hnorm := remPair3_norm n
    have hluc := (remPair3_step_lucas n).1
    have hcalc : (2 : ℤ) ^ (n - 1) *
        (2 * ((remPair3 n).2 - 2 ^ n) ^ 2 - 3 * (remPair3 n).1 * ((remPair3 n).2 - 2 ^ n) +
          6 * (remPair3 n).1 ^ 2) =
        ((2 : ℤ) ^ n) ^ 2 * (6 ^ n + 2 ^ n - lucas3 n) := by
      have hsplit : 2 * ((remPair3 n).2 - 2 ^ n) ^ 2 -
          3 * (remPair3 n).1 * ((remPair3 n).2 - 2 ^ n) + 6 * (remPair3 n).1 ^ 2 =
          (2 * (remPair3 n).2 ^ 2 - 3 * (remPair3 n).1 * (remPair3 n).2 + 6 * (remPair3 n).1 ^ 2) -
          2 ^ n * (4 * (remPair3 n).2 - 3 * (remPair3 n).1) + 2 * (2 ^ n) ^ 2 := by ring
      rw [hsplit, hnorm, hluc]
      have hpow2 : (2 : ℤ) ^ (n - 1) * 2 = 2 ^ n := by
        simp [hn_def, pow_succ]
      have h12 : (12 : ℤ) ^ n = 2 ^ n * 6 ^ n := by
        rw [← mul_pow]; norm_num
      rw [h12]
      calc (2 : ℤ) ^ (n - 1) * (2 * (2 ^ n * 6 ^ n) - 2 ^ n * (2 * lucas3 n) + 2 * (2 ^ n) ^ 2)
          = ((2 : ℤ) ^ (n - 1) * 2) * (2 ^ n * (6 ^ n + 2 ^ n - lucas3 n)) := by ring
        _ = (2 : ℤ) ^ n * (2 ^ n * (6 ^ n + 2 ^ n - lucas3 n)) := by rw [hpow2]
        _ = ((2 : ℤ) ^ n) ^ 2 * (6 ^ n + 2 ^ n - lucas3 n) := by ring
    rw [hcalc] at hmul
    have hne : ((2 : ℤ) ^ n) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hne hmul.symm

/-- Band `m = 3` exact resultant identity over `ℤ`:
`11 * Res(G_n, 2X^2 + 3X + 6) = 6^n + 2^n - lucas3 n` for all `n ≥ 1`. -/
public theorem eleven_mul_resultant_geomPoly_quad3_int {n : ℕ} (hn : 1 ≤ n) :
    11 * (geomPoly ℤ n).resultant (quad3 ℤ) (n - 1) 2 = 6 ^ n + 2 ^ n - lucas3 n := by
  have hcomm : ((X : ℤ[X]) ^ n - 1).resultant (quad3 ℤ) n 2 =
      (quad3 ℤ).resultant (X ^ n - 1) 2 n := by
    rw [resultant_comm]
    have heven : Even (n * 2) := ⟨n, by omega⟩
    rw [heven.neg_one_pow, one_mul]
  have hmul := X_sub_one_mul_geomPoly ℤ n
  have hdegX : (X - 1 : ℤ[X]).natDegree = 1 := natDegree_X_sub_C (1 : ℤ)
  have hdegG : (geomPoly ℤ n).natDegree = n - 1 := natDegree_geomPoly ℤ hn
  have hres := resultant_mul_left (X - 1 : ℤ[X]) (geomPoly ℤ n) (quad3 ℤ) 2
    (le_of_eq natDegree_quad3_int)
  rw [hmul, hdegX, hdegG, Nat.add_sub_cancel' hn, hcomm,
      resultant_quad3_X_pow_sub_one_int hn] at hres
  have hlin : (X - 1 : ℤ[X]).resultant (quad3 ℤ) 1 2 = 11 := by
    have hx : (X - 1 : ℤ[X]) = (X - C (1 : ℤ)) ^ 1 := by simp
    rw [hx, resultant_X_sub_C_pow_left (1 : ℤ) (quad3 ℤ) 1 2 (le_of_eq natDegree_quad3_int)]
    unfold quad3
    simp
  rw [hlin] at hres
  exact hres.symm

/-- Band `m = 3` exact resultant identity over ANY commutative ring `R`:
`11 * Res(G_n, 2X^2 + 3X + 6) = 6^n + 2^n - lucas3 n` for all `n ≥ 1`. -/
public theorem eleven_mul_resultant_geomPoly_quad3 (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (11 : R) * (geomPoly R n).resultant (quad3 R) (n - 1) 2 =
      (6 : R) ^ n + (2 : R) ^ n - (lucas3 n : R) := by
  have h := congrArg (Int.castRingHom R) (eleven_mul_resultant_geomPoly_quad3_int hn)
  rw [map_mul, ← resultant_map_map (geomPoly ℤ n) (quad3 ℤ) (n - 1) 2 (Int.castRingHom R),
      geomPoly_map, quad3_map] at h
  simpa using h

/-! ### Section 4: General Frobenius-power resultant formulas over any field `F` -/

/-- Band `m = 2` Frobenius resultant formula over any field `F` with `2, 3 ≠ 0` and odd `n`.
Here `H_2(X) = X + 2⁻¹ X^2` is the reduced `p`-cleared polynomial for `2 p^r ≤ n < 3 p^r`. -/
public theorem band2_frobenius_resultant {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) {n : ℕ} (hn : Odd n) (q : ℕ) :
    let H2 : F[X] := X + C (2 : F)⁻¹ * X ^ 2
    (geomPoly F n).resultant (H2 ^ q) (n - 1) (2 * q) =
      ((2 : F)⁻¹ ^ (n - 1) * ((3 : F)⁻¹ * ((2 : F) ^ n + 1))) ^ q := by
  intro H2
  have hn1 : 1 ≤ n := by rcases hn with ⟨m, rfl⟩; omega
  have hH2_eq : H2 = C (2 : F)⁻¹ * (X * (X + C 2)) := by
    simp only [H2]
    have hi : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
    calc X + C (2 : F)⁻¹ * X ^ 2
        = C ((2 : F)⁻¹ * 2) * X + C (2 : F)⁻¹ * X ^ 2 := by rw [hi, map_one, one_mul]
      _ = C (2 : F)⁻¹ * (X * (X + C 2)) := by rw [map_mul]; ring
  have hdegH2 : H2.natDegree = 2 := by
    simp only [H2]
    have hne : (2 : F)⁻¹ ≠ 0 := inv_ne_zero h2
    have hlt : (X : F[X]).natDegree < (C (2 : F)⁻¹ * X ^ 2).natDegree := by
      rw [natDegree_C_mul hne, natDegree_X_pow, natDegree_X]
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_C_mul hne, natDegree_X_pow]
  have hlcH2 : H2.leadingCoeff = (2 : F)⁻¹ := by
    rw [leadingCoeff, hdegH2]
    simp [H2, coeff_X_pow, coeff_X]
  have hlc_pow : H2.leadingCoeff ^ q ≠ 0 := by
    rw [hlcH2]
    exact pow_ne_zero _ (inv_ne_zero h2)
  have hpow_deg : (H2 ^ q).natDegree = 2 * q := by
    rw [natDegree_pow, hdegH2, mul_comm]
  rw [← hpow_deg,
      resultant_pow_right (geomPoly F n) H2 (n - 1) q
        (le_of_eq (natDegree_geomPoly F hn1)) hlc_pow,
      hdegH2]
  congr 1
  rw [hH2_eq, resultant_C_mul_right]
  have hdegX : (X : F[X]).natDegree = 1 := natDegree_X
  have hdegX2 : (X + C (2 : F)).natDegree = 1 := by
    have hlt : (C (2 : F)).natDegree < (X : F[X]).natDegree := by simp
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X]
  have hmul_r := resultant_mul_right (geomPoly F n) X (X + C 2) (n - 1)
    (le_of_eq (natDegree_geomPoly F hn1))
  rw [hdegX, hdegX2] at hmul_r
  change (2 : F)⁻¹ ^ (n - 1) * (geomPoly F n).resultant (X * (X + C 2)) (n - 1) (1 + 1) = _
  rw [hmul_r]
  have hX1 : (geomPoly F n).resultant X (n - 1) 1 = 1 := by
    have h := resultant_geomPoly_X_pow_odd F hn 1
    rwa [pow_one] at h
  rw [hX1, one_mul]
  have h3eq := three_mul_resultant_geomPoly_X_add_two F hn1
  rw [hn.neg_one_pow, sub_neg_eq_add] at h3eq
  have hres2 : (geomPoly F n).resultant (X + C 2) (n - 1) 1 =
      (3 : F)⁻¹ * ((2 : F) ^ n + 1) := by
    rw [← h3eq, ← mul_assoc, inv_mul_cancel₀ h3, one_mul]
  rw [hres2]

/-- Band `m = 3` Frobenius resultant formula over any field `F` with `2, 3, 11 ≠ 0` and odd `n`.
Here `H_3(X) = X + 2⁻¹ X^2 + 3⁻¹ X^3` is the reduced `p`-cleared polynomial for `3 p^r ≤ n < 4 p^r`. -/
public theorem band3_frobenius_resultant {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (h11 : (11 : F) ≠ 0) {n : ℕ} (hn : Odd n) (q : ℕ) :
    let H3 : F[X] := X + C (2 : F)⁻¹ * X ^ 2 + C (3 : F)⁻¹ * X ^ 3
    (geomPoly F n).resultant (H3 ^ q) (n - 1) (3 * q) =
      ((6 : F)⁻¹ ^ (n - 1) *
        ((11 : F)⁻¹ * ((6 : F) ^ n + (2 : F) ^ n - (lucas3 n : F)))) ^ q := by
  intro H3
  have hn1 : 1 ≤ n := by rcases hn with ⟨m, rfl⟩; omega
  have h6 : (6 : F) ≠ 0 := by
    have h6eq : (6 : F) = 2 * 3 := by norm_num
    rw [h6eq]; exact mul_ne_zero h2 h3
  have hH3_eq : H3 = C (6 : F)⁻¹ * (X * quad3 F) := by
    simp only [H3, quad3]
    have h62 : (6 : F)⁻¹ * 2 = (3 : F)⁻¹ := by
      apply mul_left_cancel₀ h3
      rw [mul_inv_cancel₀ h3]
      calc (3 : F) * ((6 : F)⁻¹ * 2) = (6 : F)⁻¹ * (2 * 3) := by ring
        _ = (6 : F)⁻¹ * 6 := by norm_num
        _ = 1 := inv_mul_cancel₀ h6
    have h63 : (6 : F)⁻¹ * 3 = (2 : F)⁻¹ := by
      apply mul_left_cancel₀ h2
      rw [mul_inv_cancel₀ h2]
      calc (2 : F) * ((6 : F)⁻¹ * 3) = (6 : F)⁻¹ * (2 * 3) := by ring
        _ = (6 : F)⁻¹ * 6 := by norm_num
        _ = 1 := inv_mul_cancel₀ h6
    have h66 : (6 : F)⁻¹ * 6 = 1 := inv_mul_cancel₀ h6
    calc X + C (2 : F)⁻¹ * X ^ 2 + C (3 : F)⁻¹ * X ^ 3
        = C ((6 : F)⁻¹ * 6) * X + C ((6 : F)⁻¹ * 3) * X ^ 2 +
            C ((6 : F)⁻¹ * 2) * X ^ 3 := by rw [h66, h63, h62, map_one, one_mul]
      _ = C (6 : F)⁻¹ * (X * (C 2 * X ^ 2 + C 3 * X + C 6)) := by
          simp only [map_mul]; ring
  have hdegH3 : H3.natDegree = 3 := by
    simp only [H3]
    have hne : (3 : F)⁻¹ ≠ 0 := inv_ne_zero h3
    have hlt : (X + C (2 : F)⁻¹ * X ^ 2).natDegree <
        (C (3 : F)⁻¹ * X ^ 3).natDegree := by
      rw [natDegree_C_mul hne, natDegree_X_pow]
      refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
      have hx1 : (X : F[X]).natDegree ≤ 1 := by simp
      have hx2 : (C (2 : F)⁻¹ * X ^ 2).natDegree ≤ 2 := by
        refine le_trans natDegree_mul_le ?_; simp
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_C_mul hne, natDegree_X_pow]
  have hlcH3 : H3.leadingCoeff = (3 : F)⁻¹ := by
    rw [leadingCoeff, hdegH3]
    simp [H3, coeff_X_pow, coeff_X]
  have hlc_pow : H3.leadingCoeff ^ q ≠ 0 := by
    rw [hlcH3]
    exact pow_ne_zero _ (inv_ne_zero h3)
  have hpow_deg : (H3 ^ q).natDegree = 3 * q := by
    rw [natDegree_pow, hdegH3, mul_comm]
  rw [← hpow_deg,
      resultant_pow_right (geomPoly F n) H3 (n - 1) q
        (le_of_eq (natDegree_geomPoly F hn1)) hlc_pow,
      hdegH3]
  congr 1
  rw [hH3_eq, resultant_C_mul_right]
  have hdegX : (X : F[X]).natDegree = 1 := natDegree_X
  have hdegQ : (quad3 F).natDegree = 2 := by
    unfold quad3
    have hlt : (C (3 : F) * X + C 6).natDegree < (C (2 : F) * X ^ 2).natDegree := by
      rw [natDegree_C_mul h2, natDegree_X_pow]
      refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
      have hx1 : (C (3 : F) * X).natDegree ≤ 1 := by
        refine le_trans natDegree_mul_le ?_; simp
      simp [hx1]
    have hre : C (2 : F) * X ^ 2 + C 3 * X + C 6 =
        C (2 : F) * X ^ 2 + (C 3 * X + C 6) := by ring
    rw [hre, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_C_mul h2, natDegree_X_pow]
  have hmul_r := resultant_mul_right (geomPoly F n) X (quad3 F) (n - 1)
    (le_of_eq (natDegree_geomPoly F hn1))
  rw [hdegX, hdegQ] at hmul_r
  change (6 : F)⁻¹ ^ (n - 1) * (geomPoly F n).resultant (X * quad3 F) (n - 1) (1 + 2) = _
  rw [hmul_r]
  have hX1 : (geomPoly F n).resultant X (n - 1) 1 = 1 := by
    have h := resultant_geomPoly_X_pow_odd F hn 1
    rwa [pow_one] at h
  rw [hX1, one_mul]
  have h11eq := eleven_mul_resultant_geomPoly_quad3 F hn1
  have hres3 : (geomPoly F n).resultant (quad3 F) (n - 1) 2 =
      (11 : F)⁻¹ * ((6 : F) ^ n + (2 : F) ^ n - (lucas3 n : F)) := by
    rw [← h11eq, ← mul_assoc, inv_mul_cancel₀ h11, one_mul]
  rw [hres3]

/-! ### Section 5: Kernel-verified Band `m = 3` non-square certificate for `n = 25, p = 7` -/

/-- Exact Band `m = 3` evaluation for `n = 25` mod `7`:
`Res(G_25, 2X^2 + 3X + 6) = 3 ∈ ZMod 7`, which is a quadratic non-residue mod `7`.
Since `6^(25-1) = 6^24 ≡ 1 (mod 7)` and `Res(G_25, X) = 1`, the 7-adic resultant unit
of `7 F_25` in `ZMod 7` is `3`, certifying `disc(F_25) ∉ (ℚ_7^×)^2`. -/
public theorem band3_cert_n25_p7 :
    (geomPoly (ZMod 7) 25).resultant (quad3 (ZMod 7)) 24 2 = 3 ∧
      ¬ IsSquare (3 : ZMod 7) := by
  constructor
  · have h := eleven_mul_resultant_geomPoly_quad3 (ZMod 7) (by decide : 1 ≤ 25)
    have hval : (6 : ZMod 7) ^ 25 + (2 : ZMod 7) ^ 25 - (lucas3 25 : ZMod 7) = 5 := by
      have hluc : lucas3 25 = 60538324016817 := by rfl
      rw [hluc]
      decide
    rw [hval] at h
    have hmul := congrArg (fun x : ZMod 7 => (2 : ZMod 7) * x) h
    have h211 : (2 : ZMod 7) * 11 = 1 := by decide
    have h25 : (2 : ZMod 7) * 5 = 3 := by decide
    rw [← mul_assoc, h211, one_mul, h25] at hmul
    exact hmul
  · rintro ⟨x, hx⟩
    fin_cases x <;> revert hx <;> decide

end Yamamura.Research
