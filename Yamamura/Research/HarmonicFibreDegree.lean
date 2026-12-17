module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! # Common factors of equally long harmonic rows

Deleting one denominator applies a first order Euler operator. Two
different deletions recover the polynomial and its derivative, so an
induction over subsets replaces interpolation of all Euler derivatives.
-/

public section
namespace Yamamura.Research.HarmonicFibreDegree

open Polynomial Finset

variable {K : Type*} [Field K] {P M : K[X]} {t : K}

private theorem cancel_scalar {c : K} (hc : c ≠ 0) (h : M ∣ C c * P) : M ∣ P := by
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] using
    dvd_mul_of_dvd_right h (C c⁻¹)

/-- One extra copy follows by differentiating once, even in positive
characteristic provided the current multiplicity is nonzero in the field. -/
theorem raise_power (hM : M ≠ 0) (hs : IsCoprime M (derivative M))
    {k : ℕ} (hk : (k : K) ≠ 0) (hp : M ^ k ∣ P) (hd : M ^ k ∣ derivative P) :
    M ^ (k+1) ∣ P := by
  obtain ⟨Q, rfl⟩ := hp
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk
  rw [derivative_mul, derivative_pow] at hd
  have ha := (dvd_add_left (dvd_mul_right (M ^ k) (derivative Q))).mp hd
  have hb : M ^ (k-1) * M ∣ M ^ (k-1) * (C (k : K) * (derivative M * Q)) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
    convert ha using 1
    ring
  have hq := hs.dvd_of_dvd_mul_left
    (cancel_scalar hk ((mul_dvd_mul_iff_left (pow_ne_zero _ hM)).mp hb))
  rw [pow_succ]
  exact mul_dvd_mul_left _ hq

/-- For one shift this is the row indexed by a nonzero residue modulo
the fibre length. For several shifts use the product of their denominators. -/
noncomputable def block (t : K) (u : ℕ) (s : Finset K) : K[X] :=
  ∑ j ∈ range u, C ((∏ a ∈ s, (t * (j : K) + a))⁻¹) * X ^ j

theorem coeff_block (u j : ℕ) (s : Finset K) :
    (block t u s).coeff j =
      if j < u then (∏ a ∈ s, (t * (j : K) + a))⁻¹ else 0 := by
  rw [block, ← lcoeff_apply, map_sum]
  simp [lcoeff_apply, coeff_C_mul, coeff_X_pow]

variable [DecidableEq K] {u : ℕ} {s : Finset K}

/-- Removing one row is differentiation with a linear correction. -/
theorem erase_row (h : ∀ a ∈ s, ∀ j : ℕ, j < u → t * (j : K) + a ≠ 0)
    {a : K} (ha : a ∈ s) :
    block t u (s.erase a) =
    C t * (X * derivative (block t u s)) + C a * block t u s := by
  ext j
  have he (Q : K[X]) : (X * derivative Q).coeff j = (j : K) * Q.coeff j := by
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  rw [coeff_add, coeff_C_mul, coeff_C_mul, he, coeff_block, coeff_block]
  split
  · rename_i hj
    rw [← mul_assoc, ← add_mul, ← prod_erase_mul _ (fun b => t * (j : K) + b) ha,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (h a ha j hj), one_mul]
  · simp

/-- All singleton rows sharing a separable factor away from zero
force its full power in the combined row. -/
theorem block_power (hM : M ≠ 0) (hs : IsCoprime M (derivative M))
    (hx : IsCoprime M X) (ht : t ≠ 0)
    (h : ∀ a ∈ s, ∀ j : ℕ, j < u → t * (j : K) + a ≠ 0)
    (hc : ∀ k : ℕ, 0 < k → k < s.card → (k : K) ≠ 0)
    (hr : ∀ a ∈ s, M ∣ block t u {a}) :
    M ^ s.card ∣ block t u s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hl : 1 < s.card
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hl
      let k := s.card - 1
      let Q := block t u s
      have step (i : K) (hi : i ∈ s) :
          M ^ k ∣ C t * (X * derivative Q) + C i * Q := by
        have he := ih _ (erase_ssubset hi)
          (fun z hz => h z (mem_of_mem_erase hz))
          (fun j hj hj' => hc j hj (hj'.trans (card_lt_card (erase_ssubset hi))))
          (fun z hz => hr z (mem_of_mem_erase hz))
        rw [card_erase_of_mem hi, erase_row h hi] at he
        exact he
      have hp : M ^ k ∣ Q := by
        apply cancel_scalar (sub_ne_zero.mpr hab)
        rw [map_sub, sub_mul]
        simpa only [add_sub_add_left_eq_sub] using dvd_sub (step a ha) (step b hb)
      have hd : M ^ k ∣ derivative Q := by
        exact hx.pow_left.dvd_of_dvd_mul_left (cancel_scalar ht
          ((dvd_add_left (dvd_mul_of_dvd_right hp (C a))).mp (step a ha)))
      have hk : k + 1 = s.card := Nat.sub_add_cancel (by omega)
      have he := raise_power hM hs (hc k (by omega) (by omega)) hp hd
      rw [hk] at he
      exact he
    · by_cases hz : s.card = 0
      · rw [hz, pow_zero]; exact one_dvd _
      obtain ⟨a, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
      simpa using hr a (by simp)

/-- The sum of degrees of all distinct common factors can be used
as the degree of M. No hypothesis about splitting into linear factors. -/
theorem row_bound (hM : M ≠ 0) (hs : IsCoprime M (derivative M))
    (hx : IsCoprime M X) (ht : t ≠ 0) (hu : 0 < u)
    (h : ∀ a ∈ s, ∀ j : ℕ, j < u → t * (j : K) + a ≠ 0)
    (hc : ∀ k : ℕ, 0 < k → k < s.card → (k : K) ≠ 0)
    (hr : ∀ a ∈ s, M ∣ block t u {a}) :
    s.card * M.natDegree ≤ u - 1 := by
  have hp := block_power hM hs hx ht h hc hr
  have hn : block t u s ≠ 0 := by
    intro he
    have he' := congrArg (fun P : K[X] => P.coeff 0) he
    change (block t u s).coeff 0 = (0 : K[X]).coeff 0 at he'
    rw [coeff_block, ite_eq_left hu, coeff_zero] at he'
    exact inv_ne_zero (prod_ne_zero_iff.mpr (fun a ha => h a ha 0 hu)) he'
  have hd : (block t u s).natDegree ≤ u - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_block, ite_eq_right (show ¬j < u by omega)]
  simpa only [natDegree_pow, Nat.mul_comm] using (natDegree_le_of_dvd hp hn).trans hd

/-- Combine the short and long rows of lengths q and q+1. The input
sets consist of their shifts in the coefficient field. The output is
the product of orbit length F and relative degree w, multiplied by p. -/
theorem clipped_bound (hM : M ≠ 0) (hs : IsCoprime M (derivative M))
    (hx : IsCoprime M X) (ht : t ≠ 0)
    (A B : Finset K) (q w F p n : ℕ) (hq : 0 < q)
    (hw : w = A.card + B.card) (hF : F = w * M.natDegree)
    (hn : p * (w*q + B.card) ≤ n)
    (hc : ∀ k : ℕ, 0 < k → k < w → (k : K) ≠ 0)
    (ha : ∀ a ∈ A, ∀ j : ℕ, j < q → t * (j : K) + a ≠ 0)
    (hb : ∀ a ∈ B, ∀ j : ℕ, j < q+1 → t * (j : K) + a ≠ 0)
    (hra : ∀ a ∈ A, M ∣ block t q {a}) (hrb : ∀ a ∈ B, M ∣ block t (q+1) {a}) :
    p * F * w ≤ 2 * n := by
  have h₁ := row_bound hM hs hx ht hq ha (fun k hk hl => hc k hk (by omega)) hra
  have h₂ := row_bound hM hs hx ht (Nat.succ_pos q) hb (fun k hk hl => hc k hk (by omega)) hrb
  have hf : F ≤ 2*q := by
    rw [hF, hw, Nat.add_mul]
    omega
  calc
    p * F * w ≤ p * (2*q) * w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
    _ = 2 * (p * (w*q)) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2
      ((Nat.mul_le_mul_left p (Nat.le_add_right (w*q) B.card)).trans hn)

omit [DecidableEq K] in
/-- Extract all coefficients in one residue class by contracting a
shifted polynomial. Multiplication by X avoids a special last row. -/
theorem extract_row {w i b : ℕ} (hi : 0 < i) (hw : i ≤ w)
    (hx : IsCoprime M X) (hd : expand K w M ∣ P) (hz : P.coeff 0 = 0)
    (hp : ∀ l : ℕ, 0 < l → P.coeff l = if l ≤ b then (l : K)⁻¹ else 0)
    (hu : ∀ j : ℕ, j*w+i ≤ b ↔ j < u) :
    M ∣ block (w : K) u {(i : K)} := by
  have hn : w ≠ 0 := by omega
  have he : contract w (P * X^(w-i)) = X * block (w : K) u {(i : K)} := by
    ext j
    rw [coeff_contract hn]
    cases j with
    | zero =>
      rw [zero_mul, coeff_mul_X_pow']
      simp [hz]
    | succ j =>
      rw [coeff_X_mul, Nat.succ_mul, show j*w+w = j*w+i+(w-i) by omega,
        coeff_mul_X_pow, hp _ (by omega), coeff_block]
      simp [hu, mul_comm (j : K) (w : K)]
  apply hx.dvd_of_dvd_mul_left
  rw [← he]
  obtain ⟨Q, hQ⟩ := hd
  rw [hQ, mul_comm (expand K w M), mul_assoc, mul_comm (expand K w M),
    ← mul_assoc, contract_mul_expand hn]
  exact dvd_mul_left _ _

omit [DecidableEq K] in
/-- A single divisibility by M(X^w) for the harmonic truncation
implies the degree bound, including a partially filled final row. -/
theorem harmonic_degree {w b p n : ℕ} (hw : 0 < w) (hb : w ≤ b)
    (hn : p * b ≤ n) (hc : ∀ k : ℕ, 0 < k → k ≤ b → (k : K) ≠ 0)
    (hM : M ≠ 0) (hs : IsCoprime M (derivative M)) (hx : IsCoprime M X)
    (hd : expand K w M ∣ P) (hz : P.coeff 0 = 0)
    (hp : ∀ l : ℕ, 0 < l → P.coeff l = if l ≤ b then (l : K)⁻¹ else 0) :
    p * (w * M.natDegree) * w ≤ 2 * n := by
  classical
  let q := b / w
  let r := b % w
  have hq : 0 < q := Nat.div_pos hb hw
  have hr : r < w := Nat.mod_lt b hw
  have he : w*q+r = b := Nat.div_add_mod b w
  let A := (Icc (r+1) w).image (fun a : ℕ => (a : K))
  let B := (Icc 1 r).image (fun a : ℕ => (a : K))
  have inj (x y : ℕ) (hx' : x ≤ b) (hy : y ≤ b) (h : (x : K) = y) : x = y := by
    rcases lt_trichotomy x y with hl|hl|hl
    · exact False.elim (hc (y-x) (by omega) (by omega)
        (by rw [Nat.cast_sub hl.le, h, sub_self]))
    · exact hl
    · exact False.elim (hc (x-y) (by omega) (by omega)
        (by rw [Nat.cast_sub hl.le, h, sub_self]))
  have ha : A.card = w-r := by
    unfold A
    rw [card_image_of_injOn, Nat.card_Icc]
    · omega
    · exact fun x hx' y hy h => inj x y ((mem_Icc.mp hx').2.trans hb)
        ((mem_Icc.mp hy).2.trans hb) h
  have hB : B.card = r := by
    unfold B
    rw [card_image_of_injOn, Nat.card_Icc]
    · omega
    · exact fun x hx' y hy h => inj x y ((mem_Icc.mp hx').2.trans (hr.le.trans hb))
        ((mem_Icc.mp hy).2.trans (hr.le.trans hb)) h
  have short (i j : ℕ) (hi : r+1 ≤ i ∧ i ≤ w) : j*w+i ≤ b ↔ j < q := by
    constructor
    · intro h
      by_contra! h'
      have := Nat.mul_le_mul_left w h'
      rw [mul_comm j w] at h
      omega
    · intro h
      have := Nat.mul_le_mul_left w h
      rw [Nat.mul_succ] at this
      rw [mul_comm j w]
      omega
  have long (i j : ℕ) (hi : 1 ≤ i ∧ i ≤ r) : j*w+i ≤ b ↔ j < q+1 := by
    constructor
    · intro h
      by_contra! h'
      have := Nat.mul_le_mul_left w h'
      rw [Nat.mul_succ] at this
      rw [mul_comm j w] at h
      omega
    · intro h
      have := Nat.mul_le_mul_left w (show j ≤ q by omega)
      rw [mul_comm j w]
      omega
  refine clipped_bound hM hs hx (hc w hw hb) A B q w _ p n hq (by omega) rfl
    (by rwa [hB, he]) (fun k hk hl => hc k hk (by omega)) ?_ ?_ ?_ ?_
  · intro a h j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    rw [mem_Icc] at hi
    simpa only [Nat.cast_add, Nat.cast_mul, mul_comm (j : K)] using
      hc (j*w+i) (by omega) ((short i j hi).mpr hj)
  · intro a h j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    rw [mem_Icc] at hi
    simpa only [Nat.cast_add, Nat.cast_mul, mul_comm (j : K)] using
      hc (j*w+i) (by omega) ((long i j hi).mpr hj)
  · intro a h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    rw [mem_Icc] at hi
    exact extract_row (by omega) hi.2 hx hd hz hp (fun j => short i j hi)
  · intro a h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    rw [mem_Icc] at hi
    exact extract_row hi.1 (by omega) hx hd hz hp (fun j => long i j hi)

end Yamamura.Research.HarmonicFibreDegree
